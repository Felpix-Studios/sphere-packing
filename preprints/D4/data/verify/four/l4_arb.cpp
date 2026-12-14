// Port of c4_cell.point and solid_angle_4d_arb.plackett_phi4_arb. Error model: Arb ball arithmetic for every
// transcendental step, exact rationals (fmpq) for every rational step. No floating-point arithmetic touches a
// claimed bound, except the final outward conversion of Arb endpoints to double (arf_get_d with ARF_RND_FLOOR
// or ARF_RND_CEIL), which is exact or outward by construction.
#include "l4_arb.hpp"
#include "l4_arb_ex.hpp"

#include <cmath>
#include <initializer_list>
#include <flint/acb.h>
#include <flint/acb_calc.h>
#include <flint/arb_mat.h>
#include <flint/arf.h>
#include <flint/flint.h>
#include <flint/fmpq.h>
#include <flint/fmpq_mat.h>

namespace {

// Off-diagonal index of (i, j), i != j, in the order 01, 02, 03, 12, 13, 23.
inline int off(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    static const int tab[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
    return tab[i][j];
}

// The six (i, j | k, l) splits of solid_angle_4d_arb.plackett_phi4_arb, same order.
const int PAIRS[6][4] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2}, {1, 2, 0, 3}, {1, 3, 0, 2}, {2, 3, 0, 1}};

struct Plk {
    arb_struct r[6];           // off-diagonal entries R_ij in off() order
    int skip[6];               // pair skipped iff R_ij is exactly zero (Python: `if rij == 0: continue`)
    int mode;                  // 1: fast formula (port). 2: Python formula with holomorphy checks. 0: Python as is
    slong cut_hits;            // diagnostic, see l4_arb_ex.hpp
    // fast formula: detR(t) = 1 + d2 t^2 + d3 t^3 + d4 t^4; per pair s: a = R_ij^2, cov(t) = c1 t + c2 t^2 + c3 t^3
    arb_struct d[5], a[6], c[6][4], pi2;
    acb_struct tr[6], om, sq, cov, vk, vl, tmp, tmp2, rho, as, sumA, sumB, inv, m, eps, det, sh[7];
    arb_struct rt, rt2, rdet, rom, rE, rcov, rs, ry, rat, rwv, rA, rB;
};

void plk_init(Plk* q) {
    for (int e = 0; e < 6; e++) {
        arb_init(q->r + e); acb_init(q->tr + e); arb_init(q->a + e);
        for (int k = 0; k < 4; k++) arb_init(&q->c[e][k]);
    }
    for (int k = 0; k < 5; k++) arb_init(q->d + k);
    for (int k = 0; k < 7; k++) acb_init(q->sh + k);
    arb_init(&q->pi2);
    acb_init(&q->om); acb_init(&q->sq); acb_init(&q->cov); acb_init(&q->vk); acb_init(&q->vl);
    acb_init(&q->tmp); acb_init(&q->tmp2); acb_init(&q->rho); acb_init(&q->as);
    acb_init(&q->sumA); acb_init(&q->sumB); acb_init(&q->inv); acb_init(&q->m); acb_init(&q->eps); acb_init(&q->det);
    for (arb_ptr x : {&q->rt, &q->rt2, &q->rdet, &q->rom, &q->rE, &q->rcov, &q->rs, &q->ry, &q->rat, &q->rwv, &q->rA,
                      &q->rB})
        arb_init(x);
    q->cut_hits = 0;
}

void plk_clear(Plk* q) {
    for (int e = 0; e < 6; e++) {
        arb_clear(q->r + e); acb_clear(q->tr + e); arb_clear(q->a + e);
        for (int k = 0; k < 4; k++) arb_clear(&q->c[e][k]);
    }
    for (int k = 0; k < 5; k++) arb_clear(q->d + k);
    for (int k = 0; k < 7; k++) acb_clear(q->sh + k);
    arb_clear(&q->pi2);
    acb_clear(&q->om); acb_clear(&q->sq); acb_clear(&q->cov); acb_clear(&q->vk); acb_clear(&q->vl);
    acb_clear(&q->tmp); acb_clear(&q->tmp2); acb_clear(&q->rho); acb_clear(&q->as);
    acb_clear(&q->sumA); acb_clear(&q->sumB); acb_clear(&q->inv); acb_clear(&q->m); acb_clear(&q->eps);
    acb_clear(&q->det);
    for (arb_ptr x : {&q->rt, &q->rt2, &q->rdet, &q->rom, &q->rE, &q->rcov, &q->rs, &q->ry, &q->rat, &q->rwv, &q->rA,
                      &q->rB})
        arb_clear(x);
}

// Coefficients of the fast formula from R (ball arithmetic: each coefficient ball contains the exact coefficient
// of the polynomial built from any matrix inside the R balls, in particular from the exact R).
void plk_coeffs(Plk* q, slong prec) {
    arb_t u, v;
    arb_init(u); arb_init(v);
    arb_srcptr r = q->r;
    auto R = [&](int i, int j) { return r + off(i, j); };
    // det(I + t (R - I)) for symmetric R with unit diagonal, x_ab = t R_ab:
    //   1 - sum_edges x^2 + 2 sum_triangles x_ab x_bc x_ca + sum_matchings x_ab^2 x_cd^2 - 2 sum_4cycles x x x x.
    arb_one(q->d + 0);
    arb_zero(q->d + 1);
    arb_zero(q->d + 2);
    for (int e = 0; e < 6; e++) arb_submul(q->d + 2, r + e, r + e, prec);
    arb_zero(q->d + 3);
    const int tri[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
    for (auto& T : tri) {
        arb_mul(u, R(T[0], T[1]), R(T[1], T[2]), prec);
        arb_addmul(q->d + 3, u, R(T[0], T[2]), prec);
    }
    arb_mul_2exp_si(q->d + 3, q->d + 3, 1);
    arb_zero(q->d + 4);
    const int mt[3][4] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2}};
    for (auto& M : mt) {
        arb_mul(u, R(M[0], M[1]), R(M[2], M[3]), prec);
        arb_addmul(q->d + 4, u, u, prec);
    }
    const int cyc[3][4] = {{0, 1, 2, 3}, {0, 1, 3, 2}, {0, 2, 1, 3}};    // cycles a-b-c-d-a
    arb_zero(v);
    for (auto& C : cyc) {
        arb_mul(u, R(C[0], C[1]), R(C[1], C[2]), prec);
        arb_mul(u, u, R(C[2], C[3]), prec);
        arb_addmul(v, u, R(C[3], C[0]), prec);
    }
    arb_mul_2exp_si(v, v, 1);
    arb_sub(q->d + 4, q->d + 4, v, prec);
    for (int s = 0; s < 6; s++) {
        const int i = PAIRS[s][0], j = PAIRS[s][1], k = PAIRS[s][2], l = PAIRS[s][3];
        arb_sqr(q->a + s, R(i, j), prec);
        // cov(t) = R_kl t - (R_ik R_il + R_jk R_jl) t^2 + (R_ij (R_ik R_jl + R_jk R_il) - R_kl R_ij^2) t^3
        arb_zero(&q->c[s][0]);
        arb_set(&q->c[s][1], R(k, l));
        arb_mul(&q->c[s][2], R(i, k), R(i, l), prec);
        arb_addmul(&q->c[s][2], R(j, k), R(j, l), prec);
        arb_neg(&q->c[s][2], &q->c[s][2]);
        arb_mul(u, R(i, k), R(j, l), prec);
        arb_addmul(u, R(j, k), R(i, l), prec);
        arb_mul(u, u, R(i, j), prec);
        arb_submul(u, R(k, l), q->a + s, prec);
        arb_set(&q->c[s][3], u);
    }
    arb_const_pi(&q->pi2, prec);
    arb_mul_2exp_si(&q->pi2, &q->pi2, 1);
    arb_clear(u); arb_clear(v);
}

// asin is holomorphic off the cuts (-inf, -1] and [1, inf). The ball z misses both cuts iff its imaginary part
// excludes 0 or its real part lies strictly inside (-1, 1). arb comparisons are certain (true for all points).
int asin_ok(const acb_t z) {
    if (!arb_contains_zero(acb_imagref(z))) return 1;
    arb_t a, one;
    arb_init(a); arb_init(one);
    arb_abs(a, acb_realref(z));
    arb_one(one);
    int ok = arb_lt(a, one);
    arb_clear(a); arb_clear(one);
    return ok;
}

thread_local slong g_evals[2] = {0, 0};   // diagnostic counters (order 0, order 1), per thread

// Reference integrand (modes 0 and 2), the formula of solid_angle_4d_arb.plackett_phi4_arb:
// sum over pairs of R_ij/sqrt(1 - t^2 R_ij^2) (1/4 + asin(rho)/(2 pi)), rho = cov/sqrt(var_k var_l).
// Computed as sumA/4 + sumB/(2 pi) with sumA = sum R_ij/sqrt(om), sumB = sum R_ij asin(rho)/sqrt(om).
// Products t R_ab are formed once per call (6 instead of 36 in the Python closure); same enclosed values.
int integrand_ref(acb_ptr out, const acb_t t, void* param, slong order, slong prec) {
    Plk* q = static_cast<Plk*>(param);
    g_evals[order == 1]++;
    if (order > 1) { acb_indeterminate(out); return 0; }    // acb_calc_integrate only asks for order 0 or 1
    const int an = (order == 1);
    const int strict = q->mode != 0;
    for (int e = 0; e < 6; e++) acb_mul_arb(q->tr + e, t, q->r + e, prec);
    acb_zero(&q->sumA);
    acb_zero(&q->sumB);
    int hit = 0;
    for (int s = 0; s < 6; s++) {
        const int i = PAIRS[s][0], j = PAIRS[s][1], k = PAIRS[s][2], l = PAIRS[s][3];
        if (q->skip[off(i, j)]) continue;
        acb_srcptr rij = q->tr + off(i, j), rik = q->tr + off(i, k), ril = q->tr + off(i, l);
        acb_srcptr rjk = q->tr + off(j, k), rjl = q->tr + off(j, l), rkl = q->tr + off(k, l);
        // om = 1 - r_ij^2
        acb_sqr(&q->om, rij, prec);
        acb_neg(&q->om, &q->om);
        acb_add_ui(&q->om, &q->om, 1, prec);
        // cov = r_kl om - (r_ik r_il + r_jk r_jl - r_ij (r_ik r_jl + r_jk r_il))
        acb_mul(&q->tmp, rik, rjl, prec);
        acb_addmul(&q->tmp, rjk, ril, prec);
        acb_mul(&q->tmp, &q->tmp, rij, prec);
        acb_mul(&q->tmp2, rik, ril, prec);
        acb_addmul(&q->tmp2, rjk, rjl, prec);
        acb_sub(&q->tmp2, &q->tmp2, &q->tmp, prec);
        acb_mul(&q->cov, rkl, &q->om, prec);
        acb_sub(&q->cov, &q->cov, &q->tmp2, prec);
        // var_k = om - (r_ik^2 + r_jk^2 - 2 r_ij r_ik r_jk)
        acb_mul(&q->tmp, rij, rik, prec);
        acb_mul(&q->tmp, &q->tmp, rjk, prec);
        acb_mul_2exp_si(&q->tmp, &q->tmp, 1);
        acb_sqr(&q->tmp2, rik, prec);
        acb_addmul(&q->tmp2, rjk, rjk, prec);
        acb_sub(&q->tmp2, &q->tmp2, &q->tmp, prec);
        acb_sub(&q->vk, &q->om, &q->tmp2, prec);
        // var_l = om - (r_il^2 + r_jl^2 - 2 r_ij r_il r_jl)
        acb_mul(&q->tmp, rij, ril, prec);
        acb_mul(&q->tmp, &q->tmp, rjl, prec);
        acb_mul_2exp_si(&q->tmp, &q->tmp, 1);
        acb_sqr(&q->tmp2, ril, prec);
        acb_addmul(&q->tmp2, rjl, rjl, prec);
        acb_sub(&q->tmp2, &q->tmp2, &q->tmp, prec);
        acb_sub(&q->vl, &q->om, &q->tmp2, prec);
        // rho = cov / sqrt(var_k var_l)
        acb_mul(&q->tmp, &q->vk, &q->vl, prec);
        if (an && arb_contains_zero(acb_imagref(&q->tmp)) && !arb_is_positive(acb_realref(&q->tmp))) hit = 1;
        acb_sqrt_analytic(&q->sq, &q->tmp, an && strict, prec);
        acb_div(&q->rho, &q->cov, &q->sq, prec);
        // asin(rho), with the holomorphy check when asked
        if (an && !asin_ok(&q->rho)) {
            hit = 1;
            if (strict) { acb_indeterminate(out); q->cut_hits++; return 0; }
        }
        acb_asin(&q->as, &q->rho, prec);
        // 1/sqrt(om)
        if (an && arb_contains_zero(acb_imagref(&q->om)) && !arb_is_positive(acb_realref(&q->om))) hit = 1;
        acb_sqrt_analytic(&q->sq, &q->om, an && strict, prec);
        acb_set_arb(&q->tmp, q->r + off(i, j));
        acb_div(&q->inv, &q->tmp, &q->sq, prec);               // R_ij / sqrt(om)
        acb_add(&q->sumA, &q->sumA, &q->inv, prec);
        acb_addmul(&q->sumB, &q->inv, &q->as, prec);
    }
    // out = sumA/4 + sumB/(2 pi)
    acb_div_arb(&q->tmp, &q->sumB, &q->pi2, prec);
    acb_mul_2exp_si(out, &q->sumA, -2);
    acb_add(out, out, &q->tmp, prec);
    // mode 2: count cut hits; mode 0: count only the calls where Python's integrand met a cut with the analytic
    // flag set and still returned a finite value (FLINT then trusts that value as a bound on a holomorphic function)
    if (hit && (strict || acb_is_finite(out))) q->cut_hits++;
    return 0;
}

// Taylor shift: sh[0..n] = coefficients of p(m + e) for p(x) = sum c[k] x^k; then value at the ball eps.
void shifted_eval(acb_t res, arb_srcptr c, int n, Plk* q, slong prec) {
    for (int k = 0; k <= n; k++) acb_set_arb(q->sh + k, c + k);
    for (int i = 0; i < n; i++)
        for (int k = n - 1; k >= i; k--) acb_addmul(q->sh + k, &q->m, q->sh + k + 1, prec);
    acb_set(res, q->sh + n);
    for (int k = n - 1; k >= 0; k--) {
        acb_mul(res, res, &q->eps, prec);
        acb_add(res, res, q->sh + k, prec);
    }
}

// One complex (or wide real) ball t = m + eps, m the exact midpoint, eps the radii around 0. Returns 1 and sets out
// to an enclosure of the integrand on t, or returns 0 when a branch check fails (an = 1 asks for the checks).
int complex_box(acb_t out, const acb_t t, int an, Plk* q, slong prec) {
    acb_get_mid(&q->m, t);
    acb_zero(&q->eps);
    mag_set(arb_radref(acb_realref(&q->eps)), arb_radref(acb_realref(t)));
    mag_set(arb_radref(acb_imagref(&q->eps)), arb_radref(acb_imagref(t)));
    shifted_eval(&q->det, q->d, 4, q, prec);
    acb_zero(&q->sumA);
    acb_zero(&q->sumB);
    arb_struct omc[3];
    arb_init(omc + 0); arb_init(omc + 1); arb_init(omc + 2);
    arb_one(omc + 0);
    int bad = 0;
    for (int s = 0; s < 6 && !bad; s++) {
        const int i = PAIRS[s][0], j = PAIRS[s][1];
        if (q->skip[off(i, j)]) continue;
        arb_neg(omc + 2, q->a + s);
        shifted_eval(&q->om, omc, 2, q, prec);
        shifted_eval(&q->cov, q->c[s], 3, q, prec);
        acb_mul(&q->tmp, &q->om, &q->det, prec);
        // sqrt is holomorphic off (-inf, 0]: the ball must have Im excluding 0 or Re > 0
        if (an && arb_contains_zero(acb_imagref(&q->tmp)) && !arb_is_positive(acb_realref(&q->tmp))) bad = 1;
        if (an && arb_contains_zero(acb_imagref(&q->om)) && !arb_is_positive(acb_realref(&q->om))) bad = 1;
        if (bad) break;
        // u = sqrt(E). atan(cov/u) = (log(u + i cov) - log(u - i cov)) / (2 i): both sides are holomorphic where
        // Re(u + i cov) > 0 and Re(u - i cov) > 0 (principal logs; their arguments then lie in (-pi/2, pi/2), so
        // 1 + y^2 = (u + i cov)(u - i cov)/u^2 is off (-inf, 0] and atan is holomorphic too), and they agree on
        // real t, where u > 0. This avoids dividing two wide complex balls.
        acb_sqrt_analytic(&q->sq, &q->tmp, an, prec);
        acb_mul_onei(&q->tmp2, &q->cov);
        acb_add(&q->rho, &q->sq, &q->tmp2, prec);            // u + i cov
        acb_sub(&q->vk, &q->sq, &q->tmp2, prec);             // u - i cov
        if (an && (!arb_is_positive(acb_realref(&q->rho)) || !arb_is_positive(acb_realref(&q->vk)))) {
            bad = 1;
            break;
        }
        acb_log_analytic(&q->rho, &q->rho, an, prec);
        acb_log_analytic(&q->vk, &q->vk, an, prec);
        acb_sub(&q->as, &q->rho, &q->vk, prec);
        acb_div_onei(&q->as, &q->as);
        acb_mul_2exp_si(&q->as, &q->as, -1);
        acb_sqrt_analytic(&q->sq, &q->om, an, prec);
        acb_set_arb(&q->tmp, q->r + off(i, j));
        acb_div(&q->inv, &q->tmp, &q->sq, prec);
        acb_add(&q->sumA, &q->sumA, &q->inv, prec);
        acb_addmul(&q->sumB, &q->inv, &q->as, prec);
    }
    arb_clear(omc + 0); arb_clear(omc + 1); arb_clear(omc + 2);
    if (bad) return 0;
    acb_div_arb(&q->tmp, &q->sumB, &q->pi2, prec);
    acb_mul_2exp_si(out, &q->sumA, -2);
    acb_add(out, out, &q->tmp, prec);
    return acb_is_finite(out) || !an;
}

// Cheap order-1 evaluation. acb_calc_integrate calls the integrand with the analytic flag on a box around an
// ellipse and needs (i) holomorphy on the box and (ii) an enclosure of the values; the ball [0 +/- M] with
// M >= sup |f| on the box is such an enclosure. Here M comes from magnitude bounds only, all rounded outward by
// FLINT's mag functions:
//   |R_ij / sqrt(om)| <= |R_ij|_hi / sqrt(|om|_lo),  |y| = |cov / sqrt(E)| <= |cov|_hi / sqrt(|E|_lo) =: Y < 1,
//   |atan(y)| <= sum |y|^(2n+1)/(2n+1) <= Y / (1 - Y^2)   (power series of atan, radius 1),
//   |f| <= sum over pairs |R_ij/sqrt(om)| (1/4 + |atan(y)| c),  c = 0.1591549431 >= 1/(2 pi).
// Holomorphy: om and E = om det R(t) off (-inf, 0] (sqrt holomorphic and nonzero), and |y| < 1 keeps y off the
// cuts of atan (|Im y| >= 1). The function is then the same analytic continuation as in complex_box.
// Returns 0 (caller falls back to complex_box) when Y < 1 or a positivity test cannot be certified.
int bound_box(acb_t out, const acb_t t, Plk* q, slong prec) {
    acb_get_mid(&q->m, t);
    acb_zero(&q->eps);
    mag_set(arb_radref(acb_realref(&q->eps)), arb_radref(acb_realref(t)));
    mag_set(arb_radref(acb_imagref(&q->eps)), arb_radref(acb_imagref(t)));
    shifted_eval(&q->det, q->d, 4, q, prec);
    arb_struct omc[3];
    arb_init(omc + 0); arb_init(omc + 1); arb_init(omc + 2);
    arb_one(omc + 0);
    mag_t M, omlo, Elo, covhi, y, den, w, u, c;
    mag_init(M); mag_init(omlo); mag_init(Elo); mag_init(covhi); mag_init(y); mag_init(den); mag_init(w);
    mag_init(u); mag_init(c);
    mag_set_d(c, 0.1591549431);                 // mag_set_d rounds up; 0.1591549431 > 1/(2 pi) = 0.15915494309...
    int ok = 1;
    for (int s = 0; s < 6 && ok; s++) {
        const int i = PAIRS[s][0], j = PAIRS[s][1];
        if (q->skip[off(i, j)]) continue;
        arb_neg(omc + 2, q->a + s);
        shifted_eval(&q->om, omc, 2, q, prec);
        shifted_eval(&q->cov, q->c[s], 3, q, prec);
        acb_mul(&q->tmp, &q->om, &q->det, prec);
        if (arb_contains_zero(acb_imagref(&q->tmp)) && !arb_is_positive(acb_realref(&q->tmp))) { ok = 0; break; }
        if (arb_contains_zero(acb_imagref(&q->om)) && !arb_is_positive(acb_realref(&q->om))) { ok = 0; break; }
        acb_get_mag_lower(omlo, &q->om);
        acb_get_mag_lower(Elo, &q->tmp);
        acb_get_mag(covhi, &q->cov);
        if (mag_is_zero(omlo) || mag_is_zero(Elo) || !mag_is_finite(covhi)) { ok = 0; break; }
        mag_sqrt_lower(u, Elo);
        mag_div(y, covhi, u);                        // Y >= |y|
        mag_mul(u, y, y);
        mag_one(den);
        mag_sub_lower(den, den, u);                  // 1 - Y^2, rounded down
        if (mag_is_zero(den) || mag_cmp_2exp_si(y, 0) >= 0) { ok = 0; break; }
        mag_div(y, y, den);                          // |atan(y)| bound
        mag_mul(y, y, c);
        mag_one(u);
        mag_mul_2exp_si(u, u, -2);
        mag_add(y, y, u);                            // 1/4 + |atan| / (2 pi)
        arb_get_mag(w, q->r + off(i, j));
        mag_sqrt_lower(u, omlo);
        mag_div(w, w, u);                            // |R_ij / sqrt(om)|
        mag_mul(w, w, y);
        mag_add(M, M, w);
    }
    arb_clear(omc + 0); arb_clear(omc + 1); arb_clear(omc + 2);
    if (ok && mag_is_finite(M)) {
        acb_zero(out);
        mag_set(arb_radref(acb_realref(out)), M);
        mag_set(arb_radref(acb_imagref(out)), M);
    } else ok = 0;
    mag_clear(M); mag_clear(omlo); mag_clear(Elo); mag_clear(covhi); mag_clear(y); mag_clear(den); mag_clear(w);
    mag_clear(u); mag_clear(c);
    return ok;
}

// Fast integrand (mode 1). Same function of t on [0, 1] as integrand_ref, by two identities:
// (a) vk vl - cov^2 = om det R(t), R(t) = I + t (R - I): with B = [[1, x_ij], [x_ij, 1]], det B = om and the
//     Schur complement of B in R(t) is S = [[vk, cov], [cov, vl]] / om, so det R(t) = om det S = (vk vl - cov^2)/om.
// (b) For real t in [0, 1] and R positive definite, R(t) is positive definite, so om > 0, vk > 0, vl > 0 and
//     det R(t) > 0, and asin(rho) = atan(rho / sqrt(1 - rho^2)) = atan(cov / sqrt(om det R(t))).
// So the integrand is sum over pairs R_ij om^(-1/2) (1/4 + atan(cov / sqrt(om det R(t))) / (2 pi)), with om, cov and
// det R(t) polynomials in t whose coefficients are precomputed. On a complex ball (complex_box) every branch is
// checked (both sqrt arguments off (-inf, 0], both log arguments with Re > 0), so the result is holomorphic on the
// connected ball and equals the real integrand on the real points of the ball in [0, 1]: by the identity theorem it
// is the analytic continuation FLINT's error bound needs. Polynomials are evaluated in shifted (centred) form on
// non-point balls, which cuts the overestimation of ball arithmetic and lets acb_calc_integrate use larger
// subintervals. R positive definite is checked in l4_plackett_phi4_ex (ball Sylvester test) before integrating;
// the real path also refuses any node where om or om det R(t) is not certainly positive.
int integrand_fast(acb_ptr out, const acb_t t, void* param, slong order, slong prec) {
    Plk* q = static_cast<Plk*>(param);
    g_evals[order == 1]++;
    if (order > 1) { acb_indeterminate(out); return 0; }
    const int an = (order == 1);
    if (arb_is_zero(acb_imagref(t)) && mag_cmp_2exp_si(arb_radref(acb_realref(t)), -30) <= 0) {
        // real path: t is a real ball of radius <= 2^-30 (the Gauss-Legendre nodes)
        arb_set(&q->rt, acb_realref(t));
        arb_sqr(&q->rt2, &q->rt, prec);
        arb_mul(&q->rdet, q->d + 4, &q->rt, prec);
        arb_add(&q->rdet, &q->rdet, q->d + 3, prec);
        arb_mul(&q->rdet, &q->rdet, &q->rt, prec);
        arb_add(&q->rdet, &q->rdet, q->d + 2, prec);
        arb_mul(&q->rdet, &q->rdet, &q->rt2, prec);
        arb_add_ui(&q->rdet, &q->rdet, 1, prec);
        arb_zero(&q->rA);
        arb_zero(&q->rB);
        for (int s = 0; s < 6; s++) {
            const int i = PAIRS[s][0], j = PAIRS[s][1];
            if (q->skip[off(i, j)]) continue;
            arb_mul(&q->rom, q->a + s, &q->rt2, prec);
            arb_sub_ui(&q->rom, &q->rom, 1, prec);
            arb_neg(&q->rom, &q->rom);                      // om = 1 - a t^2
            arb_mul(&q->rE, &q->rom, &q->rdet, prec);
            if (!arb_is_positive(&q->rom) || !arb_is_positive(&q->rE)) { acb_indeterminate(out); return 0; }
            arb_mul(&q->rcov, &q->c[s][3], &q->rt, prec);
            arb_add(&q->rcov, &q->rcov, &q->c[s][2], prec);
            arb_mul(&q->rcov, &q->rcov, &q->rt, prec);
            arb_add(&q->rcov, &q->rcov, &q->c[s][1], prec);
            arb_mul(&q->rcov, &q->rcov, &q->rt, prec);
            arb_sqrt(&q->rs, &q->rE, prec);
            arb_div(&q->ry, &q->rcov, &q->rs, prec);
            arb_atan(&q->rat, &q->ry, prec);
            arb_sqrt(&q->rs, &q->rom, prec);
            arb_div(&q->rwv, q->r + off(i, j), &q->rs, prec);
            arb_add(&q->rA, &q->rA, &q->rwv, prec);
            arb_addmul(&q->rB, &q->rwv, &q->rat, prec);
        }
        arb_div(&q->rB, &q->rB, &q->pi2, prec);
        arb_mul_2exp_si(&q->rA, &q->rA, -2);
        arb_add(acb_realref(out), &q->rA, &q->rB, prec);
        arb_zero(acb_imagref(out));
        return 0;
    }
    if (an && bound_box(out, t, q, prec)) return 0;
    if (!complex_box(out, t, an, q, prec)) {
        q->cut_hits++;
        acb_indeterminate(out);
    }
    return 0;
}

}  // namespace

extern "C" int l4_plackett_phi4_ex(arb_t out, arb_srcptr R, slong tol_bits, slong prec, int mode,
                                   slong* cut_hits) {
    if (cut_hits) *cut_hits = 0;
    // Every callback in this integral writes to the same Plk workspace.
    if (flint_get_num_threads() != 1) {
        arb_indeterminate(out);
        return L4A_NOT_SERIAL;
    }
    if (prec < 16 || tol_bits < 1 || tol_bits > 100000 || mode < 0 || mode > 2) {
        arb_indeterminate(out);
        return L4A_BAD_INPUT;
    }
    for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++)
            if (!arb_equal(R + 4 * i + j, R + 4 * j + i) || !arb_is_finite(R + 4 * i + j)) {
                arb_indeterminate(out);
                return L4A_BAD_INPUT;
            }
    // R must be positive definite (Plackett's formula integrates along R(t) = I + t (R - I), which must stay
    // positive definite). Sylvester's test in ball arithmetic: every leading minor certainly positive. The balls
    // contain the exact R, so a pass proves the exact R positive definite. A failure is L4A_NOT_DOMAIN.
    {
        arb_t m2, m3, m4, u;
        arb_init(m2); arb_init(m3); arb_init(m4); arb_init(u);
        arb_mat_t W;
        arb_mat_init(W, 4, 4);
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++) {
                if (i == j) arb_one(arb_mat_entry(W, i, j));
                else arb_set(arb_mat_entry(W, i, j), R + 4 * i + j);
            }
        int pd = 1;
        for (int k = 2; k <= 4 && pd; k++) {
            arb_mat_t V;
            arb_mat_window_init(V, W, 0, 0, k, k);
            arb_mat_det(u, V, prec);
            arb_mat_window_clear(V);
            pd = arb_is_positive(u);
        }
        arb_mat_clear(W);
        arb_clear(m2); arb_clear(m3); arb_clear(m4); arb_clear(u);
        if (!pd) { arb_indeterminate(out); return L4A_NOT_DOMAIN; }
    }
    Plk q;
    plk_init(&q);
    q.mode = mode;
    for (int i = 0; i < 4; i++)
        for (int j = i + 1; j < 4; j++) {
            arb_set(q.r + off(i, j), R + 4 * i + j);
            q.skip[off(i, j)] = arb_is_zero(R + 4 * i + j);
        }
    plk_coeffs(&q, prec);
    acb_t res, a, b;
    acb_init(res); acb_init(a); acb_init(b);
    acb_zero(a);
    acb_one(b);
    mag_t tol;
    mag_init(tol);
    mag_set_ui_2exp_si(tol, 1, -tol_bits);
    acb_calc_integrate(res, mode == 1 ? integrand_fast : integrand_ref, &q, a, b, tol_bits, tol, NULL, prec);
    // The return value (success or no convergence) is ignored, as in Python: either way res is an enclosure.
    // Phi_4 = 1/16 + Re(res) / (2 pi)
    arb_div(out, acb_realref(res), &q.pi2, prec);
    arb_t c;
    arb_init(c);
    arb_set_d(c, 0.0625);
    arb_add(out, out, c, prec);
    arb_clear(c);
    if (cut_hits) *cut_hits = q.cut_hits;
    mag_clear(tol);
    acb_clear(res); acb_clear(a); acb_clear(b);
    plk_clear(&q);
    if (!arb_is_finite(out)) { arb_indeterminate(out); return L4A_NONFINITE; }
    return L4A_OK;
}

extern "C" int l4_plackett_phi4(arb_t out, arb_srcptr R, slong tol_bits, slong prec) {
    return l4_plackett_phi4_ex(out, R, tol_bits, prec, 1, nullptr);   // mode 1: fast formula
}

namespace {

// Exact rational holder for the 5x5 squared distances (vertex 4 = apex z, D(i, 4) = 2).
struct Exact {
    fmpq_t d[5][5];
    Exact() { for (auto& r : d) for (auto& x : r) fmpq_init(x); }
    ~Exact() { for (auto& r : d) for (auto& x : r) fmpq_clear(x); }
};

const int TE[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
const int E5[10][2] = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}};

int point_impl(arb_t out, const double c[6], int p, slong prec, slong tol_bits, int mode,
               slong* cut_hits) {
    if (cut_hits) *cut_hits = 0;
    if ((p != 2 && p != 3) || prec < 16 || tol_bits < 1) return L4A_BAD_INPUT;
    for (int k = 0; k < 6; k++)
        if (!std::isfinite(c[k])) return L4A_BAD_INPUT;
    Exact X;
    fmpq_t q[6];
    {
        arf_t f;
        arf_init(f);
        for (int k = 0; k < 6; k++) {
            fmpq_init(q[k]);
            arf_set_d(f, c[k]);           // exact
            arf_get_fmpq(q[k], f);        // exact
        }
        arf_clear(f);
    }
    for (int k = 0; k < 6; k++) {
        fmpq_set(X.d[TE[k][0]][TE[k][1]], q[k]);
        fmpq_set(X.d[TE[k][1]][TE[k][0]], q[k]);
    }
    for (int i = 0; i < 4; i++) {
        fmpq_set_si(X.d[i][4], 2, 1);
        fmpq_set_si(X.d[4][i], 2, 1);
    }
    int ret = L4A_OK;
    fmpq_mat_t G, Gi, Cm, Ci;
    fmpq_mat_init(G, 4, 4); fmpq_mat_init(Gi, 4, 4); fmpq_mat_init(Cm, 4, 4); fmpq_mat_init(Ci, 4, 4);
    fmpq_t P, t1, t2, gq, m;
    fmpq_init(P); fmpq_init(t1); fmpq_init(t2); fmpq_init(gq); fmpq_init(m);
    fmpq_t Qt[5][5];
    for (auto& r : Qt) for (auto& x : r) fmpq_init(x);
    arb_t th[10], Theta, C, S, h, sq2, pi, tmp, tmp2, om;
    for (auto& x : th) arb_init(x);
    arb_init(Theta); arb_init(C); arb_init(S); arb_init(h); arb_init(sq2); arb_init(pi); arb_init(tmp);
    arb_init(tmp2); arb_init(om);
    arb_ptr R = _arb_vec_init(16);

    // G[a][b] = (d(0, a+1) + d(0, b+1) - d(a+1, b+1)) / 2, a, b in 0..3 (d(x, x) = 0)
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) {
            fmpq_add(t1, X.d[0][a + 1], X.d[0][b + 1]);
            fmpq_sub(t1, t1, X.d[a + 1][b + 1]);
            fmpq_div_2exp(fmpq_mat_entry(G, a, b), t1, 1);
        }
    fmpq_mat_det(P, G);
    if (fmpq_sgn(P) <= 0 || !fmpq_mat_inv(Gi, G)) { ret = L4A_NOT_DOMAIN; goto done; }
    // Q = adj G = P inv(G); bordered Qt
    {
        fmpq_t tot, row;
        fmpq_init(tot); fmpq_init(row);
        for (int a = 0; a < 4; a++) {
            fmpq_zero(row);
            for (int b = 0; b < 4; b++) {
                fmpq_mul(Qt[a + 1][b + 1], fmpq_mat_entry(Gi, a, b), P);
                fmpq_add(row, row, Qt[a + 1][b + 1]);
            }
            fmpq_neg(Qt[0][a + 1], row);
            fmpq_neg(Qt[a + 1][0], row);
            fmpq_add(tot, tot, row);
        }
        fmpq_set(Qt[0][0], tot);
        fmpq_clear(tot); fmpq_clear(row);
    }
    // theta_pq = atan2(sqrt(P m), -Qt[p][q]); m = d(a,b) d(a,c) - g^2, g = (d(a,b) + d(a,c) - d(b,c))/2
    arb_zero(Theta);
    for (int e = 0; e < 10; e++) {
        const int pp = E5[e][0], qq = E5[e][1];
        int o[3], n = 0;
        for (int k = 0; k < 5; k++)
            if (k != pp && k != qq) o[n++] = k;
        fmpq_add(t1, X.d[o[0]][o[1]], X.d[o[0]][o[2]]);
        fmpq_sub(t1, t1, X.d[o[1]][o[2]]);
        fmpq_div_2exp(gq, t1, 1);
        fmpq_mul(m, X.d[o[0]][o[1]], X.d[o[0]][o[2]]);
        fmpq_mul(t1, gq, gq);
        fmpq_sub(m, m, t1);
        fmpq_mul(t1, P, m);                       // exact product P m
        arb_set_fmpq(tmp, t1, prec);
        arb_sqrt(tmp, tmp, prec);                  // NaN ball if P m < 0 (then non-finite at the end)
        fmpq_neg(t2, Qt[pp][qq]);
        arb_set_fmpq(tmp2, t2, prec);
        arb_atan2(th[e], tmp, tmp2, prec);
        arb_add(Theta, Theta, th[e], prec);
    }
    // C = sum_e h_e^p (S_e - pi)
    arb_const_pi(pi, prec);
    arb_sqrt_ui(sq2, 2, prec);
    arb_zero(C);
    for (int k = 0; k < 6; k++) {
        const int i = TE[k][0], j = TE[k][1];
        arb_zero(S);
        for (int e = 0; e < 10; e++) {
            const int pp = E5[e][0], qq = E5[e][1];
            if (pp != i && pp != j && qq != i && qq != j) arb_add(S, S, th[e], prec);
        }
        arb_sub(S, S, pi, prec);
        // h = (2 + sqrt2) - sqrt(D_k) (sqrt2 + 1) / 2
        arb_set_fmpq(tmp, q[k], prec);
        arb_sqrt(tmp, tmp, prec);
        arb_add_ui(tmp2, sq2, 1, prec);
        arb_mul(tmp, tmp, tmp2, prec);
        arb_mul_2exp_si(tmp, tmp, -1);
        arb_add_ui(h, sq2, 2, prec);
        arb_sub(h, h, tmp, prec);
        arb_pow_ui(h, h, (ulong)p, prec);
        arb_addmul(C, h, S, prec);
    }
    // Cm[a][b] = 1 - d(a,b)/4 off the diagonal, 1 on it; R = correlation matrix of inv(Cm)
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) {
            if (a == b) { fmpq_one(fmpq_mat_entry(Cm, a, b)); continue; }
            fmpq_div_2exp(t1, X.d[a][b], 2);
            fmpq_one(t2);
            fmpq_sub(fmpq_mat_entry(Cm, a, b), t2, t1);
        }
    // Cm = Gram(apex-to-vertex vectors)/2 must be positive definite (H a real nondegenerate 5-cell); then R is a
    // correlation matrix of a positive definite matrix, as Plackett's formula needs. Exact Sylvester test.
    // (Python does not test this; a failure here only removes V candidates, it never accepts anything.)
    for (int k = 2; k <= 4; k++) {
        fmpq_mat_t W;
        fmpq_mat_init(W, k, k);
        for (int a = 0; a < k; a++)
            for (int b = 0; b < k; b++) fmpq_set(fmpq_mat_entry(W, a, b), fmpq_mat_entry(Cm, a, b));
        fmpq_mat_det(t1, W);
        fmpq_mat_clear(W);
        if (fmpq_sgn(t1) <= 0) { ret = L4A_NOT_DOMAIN; goto done; }
    }
    if (!fmpq_mat_inv(Ci, Cm)) { ret = L4A_NOT_DOMAIN; goto done; }
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++) {
            fmpq_mul(t1, fmpq_mat_entry(Ci, a, a), fmpq_mat_entry(Ci, b, b));    // exact
            arb_set_fmpq(tmp, t1, prec);
            arb_sqrt(tmp, tmp, prec);
            arb_set_fmpq(tmp2, fmpq_mat_entry(Ci, a, b), prec);
            arb_div(R + 4 * a + b, tmp2, tmp, prec);
        }
    {
        // R[a][b] and R[b][a] are computed from the same exact inputs by the same operations except the order of
        // the exact product Ci[a][a] Ci[b][b], so they are identical balls; copy to make symmetry explicit.
        for (int a = 0; a < 4; a++)
            for (int b = a + 1; b < 4; b++) arb_set(R + 4 * b + a, R + 4 * a + b);
        slong hits = 0;
        int st = l4_plackett_phi4_ex(om, R, tol_bits, prec, mode, &hits);
        if (cut_hits) *cut_hits = hits;
        if (st != L4A_OK) { ret = st == L4A_BAD_INPUT ? L4A_NOT_DOMAIN : st; goto done; }   // BAD_INPUT: R unusable
    }
    // g = sqrt(P)/24 + 12 - 3 Theta/pi + 12 omega + C/(12 pi)
    arb_set_fmpq(out, P, prec);
    arb_sqrt(out, out, prec);
    arb_div_ui(out, out, 24, prec);
    arb_add_ui(out, out, 12, prec);
    arb_mul_ui(tmp, Theta, 3, prec);
    arb_div(tmp, tmp, pi, prec);
    arb_sub(out, out, tmp, prec);
    arb_mul_ui(tmp, om, 12, prec);
    arb_add(out, out, tmp, prec);
    arb_mul_ui(tmp, pi, 12, prec);
    arb_div(tmp, C, tmp, prec);
    arb_add(out, out, tmp, prec);
    if (!arb_is_finite(out)) ret = L4A_NONFINITE;

done:
    if (ret != L4A_OK) arb_indeterminate(out);
    _arb_vec_clear(R, 16);
    for (auto& x : th) arb_clear(x);
    arb_clear(Theta); arb_clear(C); arb_clear(S); arb_clear(h); arb_clear(sq2); arb_clear(pi); arb_clear(tmp);
    arb_clear(tmp2); arb_clear(om);
    for (auto& r : Qt) for (auto& x : r) fmpq_clear(x);
    fmpq_clear(P); fmpq_clear(t1); fmpq_clear(t2); fmpq_clear(gq); fmpq_clear(m);
    fmpq_mat_clear(G); fmpq_mat_clear(Gi); fmpq_mat_clear(Cm); fmpq_mat_clear(Ci);
    for (int k = 0; k < 6; k++) fmpq_clear(q[k]);
    return ret;
}

}  // namespace

extern "C" int l4_point_arb_ex(arb_t out, const double c[6], int p, slong prec, slong tol_bits, int mode,
                               slong* cut_hits) {
    int r = point_impl(out, c, p, prec, tol_bits, mode, cut_hits);
    if (r != L4A_OK) arb_indeterminate(out);
    return r;
}

extern "C" int l4_point_arb(arb_t out, const double c[6], int p, slong prec, slong tol_bits) {
    return l4_point_arb_ex(out, c, p, prec, tol_bits, 1, nullptr);
}

extern "C" int l4_point_bounds(const double c[6], int p, double* lo, double* hi) {
    *lo = -INFINITY;
    *hi = INFINITY;
    arb_t v;
    arb_init(v);
    int r = l4_point_arb(v, c, p, L4A_PREC, L4A_TOL_BITS);
    if (r == L4A_OK) {
        arf_t u;
        arf_init(u);
        arb_get_lbound_arf(u, v, 128);
        double a = arf_get_d(u, ARF_RND_FLOOR);
        arb_get_ubound_arf(u, v, 128);
        double b = arf_get_d(u, ARF_RND_CEIL);
        arf_clear(u);
        if (std::isfinite(a) && std::isfinite(b) && a <= b) { *lo = a; *hi = b; }
        else r = L4A_NONFINITE;
    }
    arb_clear(v);
    return r;
}

extern "C" int l4_v_test(const double c[6], int p, double slack, double* vlo, int* status) {
    if (vlo) *vlo = -INFINITY;
    if (!std::isfinite(slack)) { if (status) *status = L4A_BAD_INPUT; return 0; }
    arb_t v, s;
    arb_init(v); arb_init(s);
    int r = l4_point_arb(v, c, p, L4A_PREC, L4A_TOL_BITS);
    if (status) *status = r;
    int pass = 0;
    if (r == L4A_OK) {
        arb_set_d(s, slack);                       // exact
        arb_sub(v, v, s, L4A_PREC);                // encloses g(c) - slack
        pass = arb_is_finite(v) && arb_is_positive(v);
        if (vlo && arb_is_finite(v)) {
            arf_t u;
            arf_init(u);
            arb_get_lbound_arf(u, v, 128);
            *vlo = arf_get_d(u, ARF_RND_FLOOR);
            arf_clear(u);
        }
    }
    arb_clear(v); arb_clear(s);
    return pass;
}

extern "C" void l4_arb_thread_cleanup(void) { flint_cleanup(); }

extern "C" void l4_arb_eval_counters(slong* n0, slong* n1, int reset) {
    if (n0) *n0 = g_evals[0];
    if (n1) *n1 = g_evals[1];
    if (reset) g_evals[0] = g_evals[1] = 0;
}
