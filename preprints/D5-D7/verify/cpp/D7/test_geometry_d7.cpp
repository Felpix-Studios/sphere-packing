// C++ port of verify/D7/test_geometry_d7.py: independent checks of the n = 7 geometry and kernels
// in the D7 verifier (d7.cpp). Exit 0 only if every check passes. The checks and their order are
// those of the Python test. What replaces the Python tools, and why each check is the same check:
//   mpmath quadrature (checks 1 and 2): rigorous Arb integrals (acb_calc_integrate) with the same
//     inequalities. Check 2 integrates the plane region in the angle theta with the inner integral
//     in closed form (the cos^6 antiderivative), a derivation that shares nothing with G7/H7.
//   NumPy random samples (checks 2 and 6): the 14 points and the 40 x 7 point set that
//     np.random.default_rng(7) draws, read as hex doubles from verify/cpp/data/d7_geometry_samples.json
//     (the file was written from NumPy's stream and checked against it before the Python test was removed).
//   NumPy Gauss-Legendre quadrature (checks 4 and 5): the same rule with Arb nodes and weights,
//     evaluated in Arb.
//   LAPACK eigvalsh (check 6): a rigorous Arb Cholesky test that M + eps I is positive definite,
//     which is the statement "smallest eigenvalue > -eps" the Python test makes. The eigenvalues
//     printed on the informational lines come from a double precision Jacobi iteration and are not
//     part of the verdict.
//   mpmath gegenbauer: arb_hypgeom_gegenbauer_c.
#include <flint/acb.h>
#include <flint/acb_calc.h>
#include <flint/arb_hypgeom.h>
#include <flint/arb_mat.h>

#include <algorithm>
#include <cmath>
#include <cstring>
#include <functional>
#include <iostream>
#include <map>

#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"
#include "d7.hpp"

using py::Arb;
using py::Q;

static std::vector<std::string> FAIL;
static void check(const std::string& name, bool ok, const std::string& detail = "") {
    std::cout << (ok ? "PASS " : "FAIL ") << name << (detail.empty() ? "" : "  " + detail) << std::endl;
    if (!ok) FAIL.push_back(name);
}
static double af(const Arb& x) { return x.to_double(); }  // float(x.mid())
static Arb A(double x) { return Arb::from_double(x); }
static Arb A(long x) { return Arb(x); }

static double unhex(const std::string& h) {
    uint64_t b = std::stoull(h, nullptr, 16);
    double x;
    std::memcpy(&x, &b, 8);
    return x;
}

// ------------------------------------------------------------------ rigorous integration

struct Integrand {
    std::function<void(acb_t, const acb_t, int, slong)> f;  // out, z, analytic, prec
};
static int integrand_cb(acb_ptr out, const acb_t inp, void* param, slong order, slong prec) {
    if (order > 1) flint_abort();
    static_cast<Integrand*>(param)->f(out, inp, order != 0, prec);
    return 0;
}
// Enclosure of the integral over [a, b] of an integrand that is real on the real line.
static Arb integrate(Integrand& ic, const Arb& a, const Arb& b, slong goal_bits) {
    acb_t res, lo, hi;
    acb_init(res); acb_init(lo); acb_init(hi);
    acb_set_arb(lo, a.v);
    acb_set_arb(hi, b.v);
    mag_t tol;
    mag_init(tol);
    mag_set_ui_2exp_si(tol, 1, -goal_bits);
    acb_calc_integrate_opt_t opt;
    acb_calc_integrate_opt_init(opt);
    acb_calc_integrate(res, integrand_cb, &ic, lo, hi, goal_bits, tol, opt, py::ctx.prec);
    Arb out;
    arb_set(out.v, acb_realref(res));
    mag_clear(tol);
    acb_clear(res); acb_clear(lo); acb_clear(hi);
    return out;
}

// pi^3/6 (R^2 - z^2)^3 : the slice-volume integrand of S_7
static Arb slice_integral(const Arb& h, const Arb& R) {
    Arb r2 = R * R;
    Arb c = py::pow(Arb::pi(), 3L) / Arb(6L);
    Integrand ic;
    ic.f = [&](acb_t out, const acb_t z, int, slong prec) {
        acb_t t;
        acb_init(t);
        acb_mul(t, z, z, prec);
        acb_neg(t, t);
        acb_add_arb(t, t, r2.v, prec);
        acb_pow_ui(out, t, 3, prec);
        acb_mul_arb(out, out, c.v, prec);
        acb_clear(t);
    };
    return integrate(ic, h, R, 130);
}

// ------------------------------------------------------------------ the plane integral for Pi_7^(2)

// G(phi) = int_0^phi cos^6
static void cos6_antiderivative(acb_t out, const acb_t phi, slong prec) {
    acb_t t, s;
    acb_init(t); acb_init(s);
    acb_mul_ui(t, phi, 5, prec);
    acb_div_ui(out, t, 16, prec);
    acb_mul_ui(t, phi, 2, prec); acb_sin(s, t, prec); acb_mul_ui(s, s, 15, prec); acb_div_ui(s, s, 64, prec); acb_add(out, out, s, prec);
    acb_mul_ui(t, phi, 4, prec); acb_sin(s, t, prec); acb_mul_ui(s, s, 3, prec); acb_div_ui(s, s, 64, prec); acb_add(out, out, s, prec);
    acb_mul_ui(t, phi, 6, prec); acb_sin(s, t, prec); acb_div_ui(s, s, 192, prec); acb_add(out, out, s, prec);
    acb_clear(t); acb_clear(s);
}

// V_5(1) * int_{x = h1}^{R} int_{y >= ylo, |y| <= sqrt(R^2 - x^2)} (R^2 - x^2 - y^2)^(5/2) dy dx, the volume
// of C(v1) intersect C(v2) in R^7 computed in the plane of the two normals (the Python pi2_mp).
static Arb pi2_plane(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R, slong goal_bits) {
    Arb h1 = d1 / 2L, h2 = d2 / 2L;
    Arb V5 = Arb(8L) * py::pow(Arb::pi(), 2L) / Arb(15L);
    if (h1 >= R) return Arb(0L);
    Arb g = u.acos(), sg = g.sin(), cg = g.cos();
    Arb theta1 = (h1 / R).acos();
    // breakpoints of the angular integrand: cos(theta + g) = h2/R and cos(theta - g) = h2/R
    std::vector<Arb> cuts{Arb(0L)};
    if (h2 < R) {
        Arb a2 = (h2 / R).acos();
        std::vector<Arb> cand{a2 - g, -a2 - g, g + a2, g - a2};
        std::vector<Arb> inside;
        for (auto& t : cand) {
            if (t > Arb(0L) && t < theta1) inside.push_back(t);
            else if (!(t <= Arb(0L) || t >= theta1)) throw py::ValueError("undecided breakpoint");
        }
        std::sort(inside.begin(), inside.end(), [](const Arb& x, const Arb& y) { return x < y; });
        for (auto& t : inside) cuts.push_back(t);
    }
    cuts.push_back(theta1);
    Arb five_pi_32 = Arb(5L) * Arb::pi() / Arb(32L);
    Arb total(0L);
    for (size_t i = 0; i + 1 < cuts.size(); i++) {
        const Arb &a = cuts[i], &b = cuts[i + 1];
        Arb mid = (a + b) / 2L;
        Arb w = (h2 / R - mid.cos() * cg) / (sg * mid.sin());
        enum { FULL, PARTIAL, ZERO } kind;
        if (w <= Arb(-1L)) kind = FULL;
        else if (w >= Arb(1L)) kind = ZERO;
        else if (w > Arb(-1L) && w < Arb(1L)) kind = PARTIAL;
        else throw py::ValueError("undecided region");
        if (kind == ZERO) continue;
        Integrand ic;
        Arb R7 = py::pow(R, 7L);
        Arb c = R7 * Arb(5L) * Arb::pi() / Arb(16L);  // these three stay alive while the integrator runs
        Arb h2R = h2 / R;
        if (kind == FULL) {
            ic.f = [&](acb_t out, const acb_t z, int, slong prec) {
                acb_sin(out, z, prec);
                acb_pow_ui(out, out, 7, prec);
                acb_mul_arb(out, out, c.v, prec);
            };
        } else {
            ic.f = [&](acb_t out, const acb_t z, int analytic, slong prec) {
                acb_t s, c, w, t, phi, gv;
                acb_init(s); acb_init(c); acb_init(w); acb_init(t); acb_init(phi); acb_init(gv);
                acb_sin_cos(s, c, z, prec);
                // w = (h2/R - cos(theta) cg) / (sg sin(theta))
                acb_mul_arb(t, c, cg.v, prec);
                acb_neg(t, t);
                acb_add_arb(t, t, h2R.v, prec);
                acb_mul_arb(w, s, sg.v, prec);
                acb_div(w, t, w, prec);
                // phi = asin(w), analytic: refuse a ball that touches the cuts of asin on the real axis
                bool near_cut = analytic && arb_contains_zero(acb_imagref(w)) &&
                                !(arb_is_finite(acb_realref(w)) && arb_gt(acb_realref(w), Arb(-1L).v) && arb_lt(acb_realref(w), Arb(1L).v));
                if (near_cut || !acb_is_finite(w)) {
                    acb_indeterminate(out);
                } else {
                    acb_asin(phi, w, prec);
                    cos6_antiderivative(gv, phi, prec);
                    acb_neg(gv, gv);
                    acb_add_arb(gv, gv, five_pi_32.v, prec);
                    acb_pow_ui(t, s, 7, prec);
                    acb_mul(out, t, gv, prec);
                    acb_mul_arb(out, out, R7.v, prec);
                }
                acb_clear(s); acb_clear(c); acb_clear(w); acb_clear(t); acb_clear(phi); acb_clear(gv);
            };
        }
        total = total + integrate(ic, a, b, goal_bits);
    }
    return V5 * total;
}

// ------------------------------------------------------------------ linear algebra helpers

// rigorous: M + shift*I is positive definite (the Cholesky factorization succeeds)
static bool spd_with_shift(const std::vector<std::vector<Arb>>& M, const Arb& shift) {
    size_t n = M.size();
    arb_mat_t Am, L;
    arb_mat_init(Am, (slong)n, (slong)n);
    arb_mat_init(L, (slong)n, (slong)n);
    for (size_t i = 0; i < n; i++)
        for (size_t j = 0; j < n; j++) {
            Arb v = i == j ? M[i][j] + shift : M[i][j];
            arb_set(arb_mat_entry(Am, (slong)i, (slong)j), v.v);
        }
    int ok = arb_mat_cho(L, Am, py::ctx.prec);
    arb_mat_clear(Am);
    arb_mat_clear(L);
    return ok != 0;
}

// smallest eigenvalue of a symmetric double matrix by cyclic Jacobi (informational only)
static double min_eigenvalue(std::vector<std::vector<double>> a) {
    size_t n = a.size();
    for (int sweep = 0; sweep < 100; sweep++) {
        double off = 0;
        for (size_t i = 0; i < n; i++)
            for (size_t j = i + 1; j < n; j++) off += a[i][j] * a[i][j];
        if (off < 1e-30) break;
        for (size_t p = 0; p < n; p++)
            for (size_t q = p + 1; q < n; q++) {
                if (std::fabs(a[p][q]) < 1e-300) continue;
                double theta = (a[q][q] - a[p][p]) / (2 * a[p][q]);
                double t = (theta >= 0 ? 1.0 : -1.0) / (std::fabs(theta) + std::sqrt(theta * theta + 1));
                double c = 1 / std::sqrt(t * t + 1), s = t * c;
                for (size_t k = 0; k < n; k++) {
                    double akp = a[k][p], akq = a[k][q];
                    a[k][p] = c * akp - s * akq;
                    a[k][q] = s * akp + c * akq;
                }
                for (size_t k = 0; k < n; k++) {
                    double apk = a[p][k], aqk = a[q][k];
                    a[p][k] = c * apk - s * aqk;
                    a[q][k] = s * apk + c * aqk;
                }
            }
    }
    double m = a[0][0];
    for (size_t i = 1; i < n; i++) m = std::min(m, a[i][i]);
    return m;
}

static Arb ev_poly(const d5::Poly& p, const Arb& x) {  // sum c_i x^i by Horner, exact rational coefficients
    Arb r(0L);
    for (size_t i = p.size(); i-- > 0;) r = r * x + d5::frac_to_arb(p[i]);
    return r;
}

static Arb gegenbauer(long k, long lam_num, long lam_den, const Arb& x) {  // C_k^{lam}(x)
    Arb n(k);
    Arb m = Arb(lam_num) / Arb(lam_den);
    Arb r;
    arb_hypgeom_gegenbauer_c(r.v, n.v, m.v, x.v, py::ctx.prec);
    return r;
}

static std::string rnd4_repr(double r) {
    char buf[64];
    std::snprintf(buf, sizeof buf, "%.4f", r);
    return py::float_repr(std::strtod(buf, nullptr));
}

int main() {
    return cli::run_main([&]() -> int {
        d7::init_module();  // ctx.dps = 65, as the verifier module does at import
        std::string samples_path = util::join(cli::package_root(), "verify/cpp/data/d7_geometry_samples.json");
        js::Value samples = js::parse(util::read_file(samples_path));
        Arb R = (A(167L) / 100L).sqrt();
        // 1. cap volume and ball volume
        double worst = 0.0;
        for (double d : {2.0, 2.05, 2.14, 2.3, 2.46, 2.58}) {
            double a = af(d7::S7_point_arb(A(d), R));
            Arb I = slice_integral(A(d) / 2L, R);
            double b = af(I);
            worst = std::max(worst, std::fabs(a - b) / std::max(b, 1e-30));
        }
        check("S7 polynomial vs quadrature", worst < 1e-20, "max rel err " + py::format_e(worst, 2));
        double v7 = af(d7::V7_arb(Arb(1L)));
        Arb v7_ind = Arb(16L) * Arb::pi() * Arb::pi() * Arb::pi() / Arb(105L);
        check("V7(1) = 16 pi^3/105", std::fabs(v7 - af(v7_ind)) < 1e-15);
        double vq = af(Arb(2L) * slice_integral(Arb(0L), Arb(1L)));
        check("V7(1) = 2 S7(0; 1)", std::fabs(v7 - vq) < 1e-14, py::float_repr(v7) + " vs " + py::float_repr(vq));
        Arb two_r = Arb(2L) * R;
        check("S7(2R) encloses 0", std::fabs(af(d7::S7_point_arb(two_r, R))) < 1e-40);
        const Arb tangent_radius = Arb(5L) / 4L;
        const Arb near_tangent = (Arb(25L) / 16L + Arb::from_double(0x1p-300)).sqrt();
        check("near-tangent height comparison is undecided",
              !(tangent_radius < near_tangent) && !(tangent_radius >= near_tangent));
        check("positive parallel overlap retains a positive upper bound at undecided height",
              d7::Pi7_2_upper_corner_f64(2.5, 2.0, 1.0, near_tangent) > 0.0);
        check("parallel caps at or beyond tangency have zero overlap",
              d7::Pi7_2_upper_corner_f64(2.5, 2.0, 1.0, tangent_radius) == 0.0 &&
              d7::Pi7_2_upper_corner_f64(2.75, 2.0, 1.0, tangent_radius) == 0.0);

        // 2. pair overlap, random and branch-forcing points
        struct P3 { double d1, d2, u; };
        std::vector<P3> pts{{2.0, 2.0, 0.5}, {2.0, 2.0, 0.3}, {2.0, 2.4, 0.6}, {2.5, 2.05, 0.7}, {2.0, 2.55, 0.9},
                            {2.2, 2.2, -0.1}, {2.0, 2.0, 0.99}, {2.0, 2.5, 0.99}, {2.45, 2.0, 0.95}};
        for (const auto& row : samples.at("points").arr) pts.push_back({unhex(row.at(0L).s), unhex(row.at(1L).s), unhex(row.at(2L).s)});
        worst = 0.0;
        long nz = 0;
        double containment_gap = 0.0;
        for (const auto& p : pts) {
            double a;
            Arb closed;
            try {
                closed = d7::Pi7_2_arb_point(A(p.d1), A(p.d2), A(p.u), R);
                a = af(closed);
            } catch (const py::ValueError& e) {
                check("Pi7_2 evaluates at " + py::float_repr(p.d1) + "," + py::float_repr(p.d2) + "," + py::float_repr(p.u), false, e.what());
                continue;
            }
            Arb num = pi2_plane(A(p.d1), A(p.d2), A(p.u), R, 60);
            double b = af(num);
            if (b > 0) nz++;
            // Python: abs(a - b) / max(b, 1e-12) with doubles. Here the numerator is an upper bound of
            // |closed form - integral| over the whole enclosure and b is a lower bound of the integral.
            Arb gap = abs(closed - num);
            double gap_hi = arb_is_finite(gap.v) ? af(gap.upper()) : INFINITY;
            double err = gap_hi / std::max(arb_is_finite(num.v) ? af(num.lower()) : 0.0, 1e-12);
            (void)a;
            worst = std::max(worst, err);
            containment_gap = std::max(containment_gap, gap_hi);
        }
        check("Pi7_2 closed form vs 2D quadrature", worst < 1e-8,
              "max rel err " + py::format_e(worst, 2) + " over " + std::to_string(pts.size()) + " points, " + std::to_string(nz) + " nonzero");
        std::cout << "INFO largest upper bound of |closed form - integral| over the points: " << py::format_e(containment_gap, 2) << std::endl;

        // 3. gradient vs finite differences
        worst = 0.0;
        struct P3g { double d1, d2, u; };
        for (const auto& p : std::vector<P3g>{{2.0, 2.0, 0.5}, {2.1, 2.3, 0.6}, {2.3, 2.05, 0.45}, {2.0, 2.4, 0.8}}) {
            auto g = d7::Pi7_2_grad_arb_box(A(p.d1), A(p.d2), A(p.u), R);
            if (!g) {
                check("gradient available at " + py::float_repr(p.d1) + "," + py::float_repr(p.d2) + "," + py::float_repr(p.u), false);
                continue;
            }
            double e = 1e-7;
            auto f = [&](double a, double b, double c) { return af(d7::Pi7_2_arb_point(A(a), A(b), A(c), R)); };
            double fd[3] = {(f(p.d1 + e, p.d2, p.u) - f(p.d1 - e, p.d2, p.u)) / (2 * e), (f(p.d1, p.d2 + e, p.u) - f(p.d1, p.d2 - e, p.u)) / (2 * e),
                            (f(p.d1, p.d2, p.u + e) - f(p.d1, p.d2, p.u - e)) / (2 * e)};
            for (int i = 0; i < 3; i++) worst = std::max(worst, std::fabs(af((*g)[i]) - fd[i]) / std::max(std::fabs(fd[i]), 1e-9));
        }
        check("Pi7_2 gradient vs finite differences", worst < 1e-5, "max rel err " + py::format_e(worst, 2));
        {
            Arb b0 = A(2.1).union_(A(2.1001)), b1 = A(2.3).union_(A(2.3001)), b2 = A(0.6).union_(A(0.6001));
            auto gb = d7::Pi7_2_grad_arb_box(b0, b1, b2, R);
            auto gp = d7::Pi7_2_grad_arb_box(A(2.10005), A(2.30005), A(0.60005), R);
            bool ok = gb && gp;
            for (int i = 0; ok && i < 3; i++) ok = arb_contains((*gb)[i].v, (*gp)[i].v) != 0;
            check("Pi7_2 gradient box enclosure contains point gradient", ok);
        }

        // 4. simplex triple bound >= true overlap (direct quadrature in s-coordinates)
        {
            const int n = 36;
            std::vector<Arb> gx(n), gw(n);
            for (int k = 0; k < n; k++) arb_hypgeom_legendre_p_ui_root(gx[k].v, gw[k].v, n, (ulong)k, py::ctx.prec);
            auto pi3_true = [&](const double d[3], const double u[3]) {
                Arb u0 = A(u[0]), u1 = A(u[1]), u2 = A(u[2]);
                Arb detG = Arb(1L) - u0 * u0 - u1 * u1 - u2 * u2 + Arb(2L) * u0 * u1 * u2;
                Arb C11 = Arb(1L) - u2 * u2, C22 = Arb(1L) - u1 * u1, C33 = Arb(1L) - u0 * u0;
                Arb C12 = u1 * u2 - u0, C13 = u0 * u2 - u1, C23 = u0 * u1 - u2;
                Arb Gi[3][3] = {{C11 / detG, C12 / detG, C13 / detG}, {C12 / detG, C22 / detG, C23 / detG}, {C13 / detG, C23 / detG, C33 / detG}};
                Arb r2 = A(1.67);
                Arb h[3], smax[3];
                for (int i = 0; i < 3; i++) {
                    h[i] = A(d[i]) / 2L;
                    smax[i] = r2.sqrt() - h[i];
                }
                std::vector<Arb> P[3], W[3];
                for (int i = 0; i < 3; i++)
                    for (int k = 0; k < n; k++) {
                        P[i].push_back(Arb(1L) / 2L * smax[i] * (gx[k] + 1L) + h[i]);
                        W[i].push_back(Arb(1L) / 2L * smax[i] * gw[k]);
                    }
                Arb sum(0L);
                for (int a = 0; a < n; a++)
                    for (int b = 0; b < n; b++) {
                        Arb wab = W[0][a] * W[1][b];
                        for (int c = 0; c < n; c++) {
                            Arb Y[3] = {P[0][a], P[1][b], P[2][c]};
                            Arb q(0L);
                            for (int i = 0; i < 3; i++)
                                for (int j = 0; j < 3; j++) q = q + Y[i] * Gi[i][j] * Y[j];
                            Arb rem = r2 - q;
                            if (rem > Arb(0L)) sum = sum + rem * rem * wab * W[2][c];
                        }
                    }
                return af(py::pow(Arb::pi(), 2L) / 2L / detG.sqrt() * sum);
            };
            int bad = 0;
            std::string ratios = "[";
            struct Case { double d[3], u[3]; };
            std::vector<Case> cases{{{2, 2, 2}, {0.5, 0.5, 0.5}}, {{2, 2, 2}, {0.45, 0.5, 0.55}}, {{2, 2.1, 2.05}, {0.5, 0.52, 0.48}},
                                    {{2, 2, 2}, {0.3, 0.5, 0.5}}, {{2.1, 2.1, 2.1}, {0.55, 0.55, 0.55}}};
            for (size_t i = 0; i < cases.size(); i++) {
                const auto& c = cases[i];
                double ub = d7::pi7_3_ub_arb_on_u_box(c.d[0], c.d[1], c.d[2], c.u[0], c.u[0], c.u[1], c.u[1], c.u[2], c.u[2], R, R * R);
                double tv = pi3_true(c.d, c.u);
                double ratio = tv > 0 ? ub / tv : INFINITY;
                ratios += (i ? ", " : "") + rnd4_repr(ratio);
                if (ub < tv * (1 - 1e-6)) bad++;
            }
            ratios += "]";
            check("simplex triple bound >= true overlap", bad == 0, "ub/true = " + ratios);
        }

        // 5. Gegenbauer polynomials
        auto P7 = d7::gegenbauer_7d_rat(12);
        {
            bool ok = true;
            for (const auto& p : P7) {
                Q s(0L);
                for (const auto& c : p) s += c;
                ok = ok && s == Q(1L);
            }
            check("P_k^(7)(1) = 1", ok);
        }
        {
            const int n = 60;
            std::vector<Arb> xs(n), ws(n);
            for (int k = 0; k < n; k++) arb_hypgeom_legendre_p_ui_root(xs[k].v, ws[k].v, n, (ulong)k, py::ctx.prec);
            std::vector<std::vector<Arb>> vals(13, std::vector<Arb>(n));
            for (int i = 0; i < 13; i++)
                for (int k = 0; k < n; k++) vals[i][k] = ev_poly(P7[i], xs[k]);
            double off = 0.0;
            for (int i = 0; i < 13; i++)
                for (int j = 0; j < 13; j++) {
                    if (i == j) continue;
                    Arb s(0L);
                    for (int k = 0; k < n; k++) {
                        Arb om = Arb(1L) - xs[k] * xs[k];
                        s = s + ws[k] * om * om * vals[i][k] * vals[j][k];
                    }
                    Arb m = abs(s);
                    off = std::max(off, af(m.upper()));
                }
            check("P_k^(7) orthogonal for (1-u^2)^2", off < 1e-12, "max off-diagonal " + py::format_e(off, 1));
        }
        {
            double w = 0.0;
            for (long k = 0; k <= 8; k++) {
                d7::Dict3 Q3 = d7::build_Q_k_3d_rat(k);
                struct T3pt { double u, v, t; };
                for (const auto& p : std::vector<T3pt>{{0.3, -0.2, 0.4}, {0.5, 0.1, -0.3}, {-0.6, 0.2, 0.1}}) {
                    Arb u = A(p.u), v = A(p.v), t = A(p.t);
                    Arb val(0L);
                    for (const auto& [e, c] : Q3) val = val + d5::frac_to_arb(c) * py::pow(u, e[0]) * py::pow(v, e[1]) * py::pow(t, e[2]);
                    Arb s = (Arb(1L) - u * u) * (Arb(1L) - v * v);
                    Arb x = (t - u * v) / s.sqrt();
                    Arb ref = py::pow(s, Arb(k) / 2L) * (gegenbauer(k, 2, 1, x) / gegenbauer(k, 2, 1, Arb(1L)));
                    w = std::max(w, af(abs(val - ref).upper()));
                }
            }
            check("Q_k = s^(k/2) C_k^(2)(x)/C_k^(2)(1)", w < 1e-13, "max err " + py::format_e(w, 1));
        }

        // 6. PSD of kernels on random point sets of S^6
        std::vector<std::vector<double>> X;
        for (const auto& row : samples.at("X").arr) {
            std::vector<double> r;
            for (const auto& v : row.arr) r.push_back(unhex(v.s));
            X.push_back(r);
        }
        auto dot = [&](size_t i, size_t j) {
            Arb s(0L);
            for (int k = 0; k < 7; k++) s = s + A(X[i][k]) * A(X[j][k]);
            if (s > Arb(1L)) return Arb(1L);  // np.clip(., -1, 1)
            if (s < Arb(-1L)) return Arb(-1L);
            return s;
        };
        {
            size_t n = X.size();
            std::vector<std::vector<Arb>> Gm(n, std::vector<Arb>(n));
            for (size_t i = 0; i < n; i++)
                for (size_t j = 0; j <= i; j++) Gm[i][j] = Gm[j][i] = dot(i, j);
            bool all_pd = true;
            double min_info = INFINITY;
            for (int k = 1; k <= 10; k++) {
                std::vector<std::vector<Arb>> Pk(n, std::vector<Arb>(n));
                std::vector<std::vector<double>> Pd(n, std::vector<double>(n));
                for (size_t i = 0; i < n; i++)
                    for (size_t j = 0; j <= i; j++) {
                        Pk[i][j] = Pk[j][i] = ev_poly(P7[k], Gm[i][j]);
                        Pd[i][j] = Pd[j][i] = af(Pk[i][j]);
                    }
                all_pd = all_pd && spd_with_shift(Pk, A(1e-9));
                min_info = std::min(min_info, min_eigenvalue(Pd));
            }
            check("two-point kernels P_k^(7)(x.y) PSD on S^6", all_pd, "min eig " + py::format_e(min_info, 1));
        }
        // three-point: for fixed e in S^6, sum_{x,y} Y_k(e.x, e.y, x.y) PSD (Bachoc-Vallentin, unsymmetrized)
        std::vector<Arb> ux;
        std::vector<std::vector<Arb>> Gy;
        {
            size_t n = X.size() - 1;
            for (size_t i = 0; i < n; i++) ux.push_back(dot(0, i + 1));
            Gy.assign(n, std::vector<Arb>(n));
            for (size_t i = 0; i < n; i++)
                for (size_t j = 0; j <= i; j++) Gy[i][j] = Gy[j][i] = dot(i + 1, j + 1);
        }
        {
            size_t n = ux.size();
            bool all_pd = true;
            double worst_eig = 0.0;
            for (long k = 0; k <= 6; k++) {
                d7::Dict3 Q3 = d7::build_Q_k_3d_rat(k);
                std::vector<std::vector<Arb>> Qv(n, std::vector<Arb>(n, Arb(0L)));
                for (size_t x = 0; x < n; x++)
                    for (size_t y = 0; y < n; y++) {
                        Arb s(0L);
                        for (const auto& [e, c] : Q3) s = s + d5::frac_to_arb(c) * py::pow(ux[x], e[0]) * py::pow(ux[y], e[1]) * py::pow(Gy[x][y], e[2]);
                        Qv[x][y] = s;
                    }
                const int m = 4;
                std::vector<std::vector<Arb>> Mk(m, std::vector<Arb>(m, Arb(0L)));
                for (int i = 0; i < m; i++)
                    for (int j = 0; j < m; j++) {
                        Arb s(0L);
                        for (size_t x = 0; x < n; x++)
                            for (size_t y = 0; y < n; y++) s = s + py::pow(ux[x], (long)i) * py::pow(ux[y], (long)j) * Qv[x][y];
                        Mk[i][j] = s;
                    }
                std::vector<std::vector<Arb>> Ms(m, std::vector<Arb>(m));
                std::vector<std::vector<double>> Md(m, std::vector<double>(m));
                double maxabs = 0.0, maxabs_lo = 0.0;
                for (int i = 0; i < m; i++)
                    for (int j = 0; j < m; j++) {
                        Ms[i][j] = (Mk[i][j] + Mk[j][i]) / 2L;
                        Md[i][j] = af(Ms[i][j]);
                        maxabs = std::max(maxabs, std::fabs(af(Mk[i][j])));
                        Arb lo = abs(Mk[i][j]).lower();
                        maxabs_lo = std::max(maxabs_lo, af(lo));
                    }
                double scale = std::max(1.0, maxabs);
                double scale_lo = std::max(1.0, maxabs_lo);  // the smaller scale makes the test stricter
                all_pd = all_pd && spd_with_shift(Ms, A(1e-10) * A(scale_lo));
                worst_eig = std::min(worst_eig, min_eigenvalue(Md) / scale);
            }
            check("three-point matrices (transverse parameter 2) PSD", all_pd, "min scaled eig " + py::format_e(worst_eig, 1));
        }
        // control: transverse parameter 3/2 (the D6 slice) is not PSD in R^7 for some k (informational)
        {
            size_t n = ux.size();
            double neg = 0.0;
            for (long k = 2; k <= 6; k++) {
                std::vector<std::vector<double>> Qd(n, std::vector<double>(n));
                for (size_t x = 0; x < n; x++)
                    for (size_t y = 0; y < n; y++) {
                        if (x == y) {
                            Qd[x][y] = af(py::pow(Arb(1L) - ux[x] * ux[x], k));
                            continue;
                        }
                        Arb s = (Arb(1L) - ux[x] * ux[x]) * (Arb(1L) - ux[y] * ux[y]);
                        Arb xx = (Gy[x][y] - ux[x] * ux[y]) / s.sqrt();
                        if (xx > Arb(1L)) xx = Arb(1L);
                        if (xx < Arb(-1L)) xx = Arb(-1L);
                        Qd[x][y] = af(py::pow(s, Arb(k) / 2L) * (gegenbauer(k, 3, 2, xx) / gegenbauer(k, 3, 2, Arb(1L))));
                    }
                const int m = 3;
                std::vector<std::vector<double>> Mk(m, std::vector<double>(m, 0.0));
                for (int i = 0; i < m; i++)
                    for (int j = 0; j < m; j++) {
                        double sum = 0.0;
                        for (size_t x = 0; x < n; x++)
                            for (size_t y = 0; y < n; y++) sum += std::pow(af(ux[x]), i) * std::pow(af(ux[y]), j) * Qd[x][y];
                        Mk[i][j] = sum;
                    }
                std::vector<std::vector<double>> Ms(m, std::vector<double>(m));
                for (int i = 0; i < m; i++)
                    for (int j = 0; j < m; j++) Ms[i][j] = (Mk[i][j] + Mk[j][i]) / 2;
                neg = std::min(neg, min_eigenvalue(Ms));
            }
            std::cout << "INFO wrong-parameter control min eigenvalue " << py::format_e(neg, 2) << " (negative expected for some draws)" << std::endl;
        }

        // 7. E7 contact star at R^2 = 8/5 (reference values from an independent mpmath quadrature)
        Arb R16 = (A(8L) / 5L).sqrt();
        double S2 = af(d7::S7_point_arb(Arb(2L), R16));
        double P12 = af(d7::Pi7_2_arb_point(Arb(2L), Arb(2L), A(0.5), R16));
        check("S7(2; sqrt(8/5)) = 0.07931870591", std::fabs(S2 - 0.07931870591) < 1e-11, py::format_f(S2, 12));
        check("Pi7_2(2,2,1/2; sqrt(8/5)) = 0.000514180726698", std::fabs(P12 - 0.000514180726698) < 1e-15, py::format_f(P12, 15));
        if (!FAIL.empty()) {
            std::string names;
            for (size_t i = 0; i < FAIL.size(); i++) names += (i ? ", " : "") + FAIL[i];
            std::cout << "FAILED: " << names << std::endl;
            return 1;
        }
        std::cout << "ALL GEOMETRY CHECKS PASSED" << std::endl;
        return 0;
    });
}
