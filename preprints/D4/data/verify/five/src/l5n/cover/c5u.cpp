// Leaf PS ("P-slab" certificate) for the Level 5 score. New trusted code of the Step 3 speed-up. Needs its own review.
// Engine: the guarded tm4 engine, unchanged (ten variables). Statement and proof: PROOF-pslab.md.
//
// Idea. In the hard region the only quantity with a large relative variation over a box is P = det Gram. The
// production model expands sqrt(P) around the box centre and pays about (dP/P)^5 in each of the ten angle terms.
// Here P itself becomes a coordinate. P is a quadratic polynomial in each squared edge (Cayley-Menger). Fix an edge
// j, write x = D_j = xm + xi, |xi| <= h, and
//     P = a xi^2 + beta xi + Pm,      a, beta, Pm polynomials in the other nine edges D'.
// If dP/dx = 2 a xi + beta has one sign s on the box, then for u = P(D):
//     xi = 2 (u - Pm) / (beta + s sqrt(Delta)),   Delta = beta^2 - 4 a (Pm - u).                      (*)
// So on {D in box, u_lo <= P(D) <= u_hi} every quantity is a function of (D', u), with D_j given by (*) and
// sqrt(P) = sqrt(u). The models below are built in the variables (D', u): variable slot j holds u. The four lanes
// hold four slabs [u_lo, u_hi] of the same box. All relative variations are then small when the slabs are narrow.
//
// Every step is an op of the engine, which charges truncation and rounding to the remainder. Scalar side conditions
// use directed rounding by nextafter. Search choices (the edge j, the slab partition) do not enter the proof.
#include "c5u.hpp"
#include "../../l5/tm/tm4.hpp"
#include <cmath>
#include <cstring>
#include <cstdio>
#include <cstdlib>

namespace l5u {
using tm4::L;
using tm4::TM;
static_assert(L == 4);

static const int EDGES[10][2] = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}};
static const int EID[5][5] = {{-1, 0, 1, 2, 3}, {0, -1, 4, 5, 6}, {1, 4, -1, 7, 8}, {2, 5, 7, -1, 9}, {3, 6, 8, 9, -1}};
static const int PIDX[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
static const int PAIR[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static int QI[4][4];
static struct QIInit {
    QIInit() {
        int n = 0;
        for (int a = 0; a < 4; a++)
            for (int b = a; b < 4; b++) QI[a][b] = QI[b][a] = n++;
    }
} qi_init;

struct UWork {
    TM D[10], U, Goff[6], m2[6][6], Q[10], Qt0[4], P, t1, t2, t3;
    bool m2ok[6][6];
    TM P1, Pm, P2, A, Bt, Dl, sDl, den, rden, num, xi, Dj, sqP;
    TM g, m, sqm, y, x, nm, dn_, rd, t, at, sel1, C, sD, h, h2, term, gam;
    TM pi_c, half_pi, zero, c0, twelve, A3, c12, H3[10], Wm, Ws, cpq[10], K, Lsum, r;
    bool consts_ok = false;
    // set by ubox for the current box
    bool box_ok = false;
    int j = 0, s = 0;
    double xm = 0, hw = 0, Plo = 0, Phi = 0;
    double tg_lo[4], tg_hi[4];      // tests only: bounds of gam itself on the slabs of the last uslabs call
};
UWork *new_uwork() { return new UWork(); }
void free_uwork(UWork *w) { delete w; }

static inline const TM &G(const UWork &w, int a, int b) {
    if (a == b) return w.D[EID[0][a + 1]];
    return w.Goff[a < b ? PIDX[a][b] : PIDX[b][a]];
}
static const TM &minor2(UWork &w, int r1, int r2, int c1, int c2) {
    int rp = PIDX[r1][r2], cp = PIDX[c1][c2];
    int k1 = rp <= cp ? rp : cp, k2 = rp <= cp ? cp : rp;
    if (!w.m2ok[k1][k2]) {
        int R1 = PAIR[k1][0], R2 = PAIR[k1][1], C1 = PAIR[k2][0], C2 = PAIR[k2][1];
        tm4::mul(w.t1, G(w, R1, C1), G(w, R2, C2));
        tm4::mul(w.t2, G(w, R1, C2), G(w, R2, C1));
        tm4::sub(w.m2[k1][k2], w.t1, w.t2);
        w.m2ok[k1][k2] = true;
    }
    return w.m2[k1][k2];
}
// Gram matrix, adjugate Q and (if withP) P = det G from the models w.D[0..9]. Formulas of c5.cpp phase1.
static void gram(UWork &w, bool withP) {
    for (int a = 0; a < 4; a++)
        for (int b = a + 1; b < 4; b++) {
            TM &o = w.Goff[PIDX[a][b]];
            tm4::add(o, w.D[EID[0][a + 1]], w.D[EID[0][b + 1]]);
            tm4::sub(o, o, w.D[EID[a + 1][b + 1]]);
            tm4::scale(o, o, 0.5);
        }
    std::memset(w.m2ok, 0, sizeof w.m2ok);
    for (int i = 0; i < 4; i++)
        for (int j = i; j < 4; j++) {
            int r[3], c[3], nr = 0, nc = 0;
            for (int k = 0; k < 4; k++) {
                if (k != i) r[nr++] = k;
                if (k != j) c[nc++] = k;
            }
            TM &d = w.Q[QI[i][j]];
            tm4::mul(d, G(w, r[0], c[0]), minor2(w, r[1], r[2], c[1], c[2]));
            tm4::mul(w.t3, G(w, r[0], c[1]), minor2(w, r[1], r[2], c[0], c[2]));
            tm4::sub(d, d, w.t3);
            tm4::mul(w.t3, G(w, r[0], c[2]), minor2(w, r[1], r[2], c[0], c[1]));
            tm4::add(d, d, w.t3);
            if ((i + j) % 2) tm4::neg(d, d);
        }
    if (!withP) return;
    tm4::mul(w.P, G(w, 0, 0), w.Q[QI[0][0]]);
    for (int j = 1; j < 4; j++) {
        tm4::mul(w.t3, G(w, 0, j), w.Q[QI[0][j]]);
        tm4::add(w.P, w.P, w.t3);
    }
}
static void consts(UWork &w) {
    if (w.consts_ok) return;
    tm4::cnst(w.pi_c, tm4::PI_LO, tm4::PI_HI);
    tm4::cnst(w.half_pi, tm4::PI_LO / 2, tm4::PI_HI / 2);
    tm4::cnst(w.zero, 0.0, 0.0);
    tm4::cnst(w.c0, tm4::dn(2.0 + tm4::SQ2_LO), tm4::up(2.0 + tm4::SQ2_HI));
    tm4::cnst(w.twelve, 12.0, 12.0);
    tm4::cnst(w.A3, tm4::dn(3.0 / tm4::PI_HI), tm4::up(3.0 / tm4::PI_LO));
    tm4::cnst(w.c12, tm4::dn(1.0 / 12.0), tm4::up(1.0 / 12.0));
    w.consts_ok = true;
}
static void vars(UWork &w, const double lo[10], const double hi[10]) {
    double vlo[L], vhi[L];
    for (int k = 0; k < 10; k++) {
        for (int l = 0; l < L; l++) vlo[l] = lo[k], vhi[l] = hi[k];
        tm4::var(w.D[k], k, vlo, vhi);
    }
}

// Engine bounds of P = det G on the box (plain model in the ten edges). False if the box is not a valid input.
bool prange(UWork &w, const double lo[10], const double hi[10], double *Plo, double *Phi) {
    consts(w);
    w.box_ok = false;
    for (int k = 0; k < 10; k++)
        if (!(lo[k] >= 4.0 && lo[k] < hi[k] && hi[k] <= 8.0)) return false;
    vars(w, lo, hi);
    gram(w, true);
    double a[L], b[L];
    tm4::bound(w.P, a, b);
    if (!(std::isfinite(a[0]) && std::isfinite(b[0]))) return false;
    *Plo = a[0], *Phi = b[0];
    return true;
}

// Per-box part for a given edge j (any j in 0..9: the choice is search data). Builds P1, Pm, P2, a, beta and checks
// the sign of dP/dx. Sets w.box_ok.
bool ubox_j(UWork &w, const double lo[10], const double hi[10], int j) {
    consts(w);
    w.box_ok = false;
    if (j < 0 || j > 9) return false;
    for (int k = 0; k < 10; k++)
        if (!(lo[k] >= 4.0 && lo[k] < hi[k] && hi[k] <= 8.0)) return false;
    vars(w, lo, hi);
    // xm, h: exact doubles with xm - h = lo_j and xm + h = hi_j exactly (true for dyadic boxes; else no certificate)
    const double xm = 0.5 * (lo[j] + hi[j]), h = hi[j] - xm;
    if (!(xm - h == lo[j] && xm + h == hi[j] && xm - lo[j] == h && h > 0)) return false;
    if (!(lo[j] + hi[j] == 2.0 * xm)) return false;
    // P at D_j = lo_j, xm, hi_j (D_j a constant model): P1, Pm, P2, models in the other nine edges
    const double xs[3] = {lo[j], xm, hi[j]};
    TM *Ps[3] = {&w.P1, &w.Pm, &w.P2};
    for (int i = 0; i < 3; i++) {
        tm4::cnst(w.D[j], xs[i], xs[i]);
        gram(w, true);
        tm4::copy(*Ps[i], w.P);
    }
    // a = (P1 + P2 - 2 Pm) / (2 h^2), beta = (P2 - P1) / (2 h). 1/(2h^2) and 1/(2h) enter as enclosing intervals:
    // each is a float within 4 ulp of the real value (one or two roundings and a division), widened by 1e-15 relative.
    const double c2 = 1.0 / (2.0 * h * h), c1 = 1.0 / (2.0 * h);
    tm4::add(w.A, w.P1, w.P2);
    tm4::scale(w.t1, w.Pm, 2.0);
    tm4::sub(w.A, w.A, w.t1);
    tm4::scale_iv(w.A, w.A, c2 * (1 - 1e-15), c2 * (1 + 1e-15));
    tm4::sub(w.Bt, w.P2, w.P1);
    tm4::scale_iv(w.Bt, w.Bt, c1 * (1 - 1e-15), c1 * (1 + 1e-15));
    // sign s of dP/dx = 2 a xi + beta on the box: |2 a xi| <= 2 h max|a|
    double alo[L], ahi[L], blo[L], bhi[L];
    tm4::bound(w.A, alo, ahi);
    tm4::bound(w.Bt, blo, bhi);
    if (!(std::isfinite(alo[0]) && std::isfinite(ahi[0]) && std::isfinite(blo[0]) && std::isfinite(bhi[0]))) return false;
    const double amax = std::fmax(std::fabs(alo[0]), std::fabs(ahi[0]));
    const double slope = tm4::up(tm4::up(2.0 * h) * amax);
    int s = 0;
    if (tm4::dn(blo[0] - slope) > 0) s = 1;
    else if (tm4::up(bhi[0] + slope) < 0) s = -1;
    if (s == 0) return false;
    w.j = j, w.s = s, w.xm = xm, w.hw = h, w.box_ok = true;
    return true;
}
// As ubox_j, with j = the edge with the largest linear coefficient of P. On success w.Plo, w.Phi are engine bounds of
// P on the box.
bool ubox(UWork &w, const double lo[10], const double hi[10]) {
    double Plo, Phi;
    if (!prange(w, lo, hi, &Plo, &Phi)) return false;
    int j = 0;
    double best = -1;
    for (int k = 0; k < 10; k++) {
        const double c = std::fabs(w.P.C[1 + k][0]);     // rows 1..10 are the linear monomials
        if (c > best) best = c, j = k;
    }
    if (!ubox_j(w, lo, hi, j)) return false;
    w.Plo = Plo, w.Phi = Phi;
    return true;
}

// One evaluation on the box of the last successful ubox: n slabs [ul[l], uh[l]] of u = P. Per slab: bounds of
// r = gam - nu1 (h - xi) - nu2 (h + xi) with nu1, nu2 >= 0 chosen here (search), and ok. ok false means nothing is
// proved for that slab. With ok and a positive lower bound: gam(D) >= r > 0 at every D in the box with P(D) in the slab.
// pl (search data, may be null): the lower bound without the remainder term.
// sm (search data, may be null): per slab, sm[l][k] = sum of |coefficients| of the monomials of r that contain
// variable k (slot j is u), and sm[l][10] = (nu1 + nu2) h, the cost of the box constraint.
void uslabs(UWork &w, int n, const double ul[4], const double uh[4], double glo[4], double ghi[4], bool ok[4], double *pl, double (*sm)[11]) {
    if (n < 1 || n > L) return;
    for (int l = 0; l < n; l++) {
        ok[l] = false;
        glo[l] = w.tg_lo[l] = -INFINITY;
        ghi[l] = w.tg_hi[l] = INFINITY;
        if (pl) pl[l] = -INFINITY;
        if (sm) for (double &v : sm[l]) v = 0;
    }
    if (!w.box_ok) return;
    const int j = w.j, s = w.s;
    const double xm = w.xm, h = w.hw;
    // u on its slab, per lane
    double a[L], b[L];
    for (int l = 0; l < L; l++) {
        const int q = l < n ? l : 0;
        a[l] = ul[q], b[l] = uh[q];
        if (!(a[l] >= 0 && a[l] < b[l] && std::isfinite(b[l]))) return;
    }
    tm4::var(w.U, j, a, b);
    tm4::Ctx ctx;
    ctx.reset();
    // Delta = beta^2 - 4 a (Pm - u); xi = 2 (u - Pm) / (beta + s sqrt(Delta)); D_j = xm + xi
    tm4::sqr(w.Dl, w.Bt);
    tm4::sub(w.t1, w.Pm, w.U);
    tm4::mul(w.t2, w.A, w.t1);
    tm4::scale(w.t2, w.t2, 4.0);
    tm4::sub(w.Dl, w.Dl, w.t2);
    tm4::sqrt(ctx, w.sDl, w.Dl);
    if (s < 0) tm4::neg(w.sDl, w.sDl);
    tm4::add(w.den, w.Bt, w.sDl);
    tm4::recip(ctx, w.rden, w.den);
    tm4::sub(w.num, w.U, w.Pm);
    tm4::scale(w.num, w.num, 2.0);
    tm4::mul(w.xi, w.num, w.rden);
    tm4::cnst(w.t1, xm, xm);
    tm4::add(w.Dj, w.xi, w.t1);
    tm4::copy(w.D[j], w.Dj);
    // Gram data in the coordinates (D', u); P is u itself
    gram(w, false);
    for (int q = 0; q < 4; q++) {
        TM &o = w.Qt0[q];
        tm4::add(o, w.Q[QI[q][0]], w.Q[QI[q][1]]);
        tm4::add(o, o, w.Q[QI[q][2]]);
        tm4::add(o, o, w.Q[QI[q][3]]);
        tm4::neg(o, o);
    }
    tm4::sqrt(ctx, w.sqP, w.U);
    // phase 2 of c5.cpp, production form
    const double k_lo = tm4::dn((tm4::SQ2_LO + 1.0) / 2), k_hi = tm4::up((tm4::SQ2_HI + 1.0) / 2);
    const double a_lo = tm4::dn(3.0 / tm4::PI_HI), a_hi = tm4::up(3.0 / tm4::PI_LO);
    const double b_lo = tm4::dn(1.0 / tm4::up(12.0 * tm4::PI_HI)), b_hi = tm4::up(1.0 / tm4::dn(12.0 * tm4::PI_LO));
    for (int e = 0; e < 10; e++) {
        tm4::sqrt(ctx, w.sD, w.D[e]);
        tm4::scale_iv(w.sD, w.sD, k_lo, k_hi);
        tm4::sub(w.h, w.c0, w.sD);
        tm4::mul(w.h2, w.h, w.h);
        tm4::mul(w.H3[e], w.h2, w.h);
    }
    bool first_term = true;
    for (int e = 0; e < 10; e++) {
        int p = EDGES[e][0], q = EDGES[e][1];
        int tri[3], nt = 0;
        for (int k = 0; k < 5; k++)
            if (k != p && k != q) tri[nt++] = k;
        const int eab = EID[tri[0]][tri[1]], eac = EID[tri[0]][tri[2]], ebc = EID[tri[1]][tri[2]];
        const TM &Dab = w.D[eab], &Dac = w.D[eac], &Dbc = w.D[ebc];
        tm4::add(w.g, Dab, Dac);
        tm4::sub(w.g, w.g, Dbc);
        tm4::scale(w.g, w.g, 0.5);
        tm4::mul(w.t1, Dab, Dac);
        tm4::mul(w.t2, w.g, w.g);
        tm4::sub(w.m, w.t1, w.t2);
        tm4::sqrt(ctx, w.sqm, w.m);
        tm4::mul(w.y, w.sqP, w.sqm);
        const TM &Qtpq = p == 0 ? w.Qt0[q - 1] : w.Q[QI[p - 1][q - 1]];
        tm4::neg(w.x, Qtpq);
        bool sel[L], neg0[L];
        for (int l = 0; l < L; l++) {
            double x0 = tm4::centre(w.x, l), y0 = tm4::centre(w.y, l);
            sel[l] = std::fabs(x0) > y0;
            neg0[l] = x0 < 0;
        }
        tm4::where(w.nm, sel, w.y, w.x);
        tm4::where(w.dn_, sel, w.x, w.y);
        tm4::recip(ctx, w.rd, w.dn_);
        tm4::mul(w.t, w.nm, w.rd);
        tm4::atan(ctx, w.at, w.t);
        tm4::where(w.sel1, neg0, w.pi_c, w.zero);
        tm4::where(w.cpq[e], sel, w.sel1, w.half_pi);
        tm4::add(w.Wm, w.H3[eab], w.H3[eac]);
        tm4::add(w.Wm, w.Wm, w.H3[ebc]);
        tm4::scale_iv(w.Wm, w.Wm, b_lo, b_hi);
        tm4::sub(w.Wm, w.Wm, w.A3);
        tm4::neg(w.Ws, w.Wm);
        tm4::where(w.Ws, sel, w.Wm, w.Ws);
        tm4::mul(w.term, w.Ws, w.at);
        if (first_term) tm4::copy(w.C, w.term), first_term = false;
        else tm4::add(w.C, w.C, w.term);
    }
    for (int e = 0; e < 10; e++) {
        int i = EDGES[e][0], jj = EDGES[e][1];
        bool first = true;
        for (int f = 0; f < 10; f++) {
            int p = EDGES[f][0], q = EDGES[f][1];
            if (p != i && p != jj && q != i && q != jj) {
                if (first) tm4::copy(w.K, w.cpq[f]), first = false;
                else tm4::add(w.K, w.K, w.cpq[f]);
            }
        }
        tm4::scale_iv(w.K, w.K, b_lo, b_hi);
        tm4::sub(w.K, w.K, w.c12);
        tm4::mul(w.term, w.H3[e], w.K);
        if (e == 0) tm4::copy(w.Lsum, w.term);
        else tm4::add(w.Lsum, w.Lsum, w.term);
    }
    tm4::copy(w.K, w.cpq[0]);
    for (int f = 1; f < 10; f++) tm4::add(w.K, w.K, w.cpq[f]);
    tm4::scale_iv(w.K, w.K, a_lo, a_hi);
    tm4::scale_iv(w.gam, w.sqP, tm4::dn(1.0 / 24.0), tm4::up(1.0 / 24.0));
    tm4::add(w.gam, w.gam, w.twelve);
    tm4::add(w.gam, w.gam, w.C);
    tm4::add(w.gam, w.gam, w.Lsum);
    tm4::sub(w.gam, w.gam, w.K);
    // Box constraint. On {D in box} the model variable xi = D_j - xm satisfies h - xi >= 0 and h + xi >= 0, while the
    // coordinates (D', u) also cover points with |xi| > h. For nu1, nu2 >= 0 put
    //     r = gam - nu1 (h - xi) - nu2 (h + xi).
    // At a point of the box r <= gam. nu1, nu2 are search data: each maximises a first-order estimate of the bound.
    tm4::copy(w.r, w.gam);
    double nu[2][L];
    for (int c = 0; c < 2; c++) {
        tm4::cnst(w.t1, h, h);
        if (c == 0) tm4::sub(w.t2, w.t1, w.xi);
        else tm4::add(w.t2, w.t1, w.xi);
        for (int l = 0; l < L; l++) {
            auto lin = [&](const TM &q, int k) { return (((q.mask >> k) & 1) && q.lo <= 1 && q.deg >= 1) ? q.C[1 + k][l] : 0.0; };
            auto high = [&](const TM &q) { return q.nrm[2][l] + q.nrm[3][l] + q.nrm[4][l] + q.rem[l]; };
            const double a0 = w.r.C[0][l], b0 = w.t2.C[0][l], ah = high(w.r), bh = high(w.t2);
            auto F = [&](double v) {
                double f = a0 - v * b0 - ah - v * bh;
                for (int k = 0; k < 10; k++) f -= std::fabs(lin(w.r, k) - v * lin(w.t2, k));
                return f;
            };
            double best = 0, bv = F(0);
            for (int k = 0; k < 10; k++) {
                const double bk = lin(w.t2, k);
                if (bk == 0) continue;
                const double v = lin(w.r, k) / bk;
                if (!(v > 0) || !std::isfinite(v)) continue;
                const double f = F(v);
                if (f > bv) bv = f, best = v;
            }
            nu[c][l] = best;
        }
        tm4::scale(w.t3, w.t2, nu[c]);
        tm4::sub(w.r, w.r, w.t3);
    }
    double mu[L];
    for (int l = 0; l < L; l++) mu[l] = (nu[0][l] >= 0 && nu[1][l] >= 0 && std::isfinite(nu[0][l]) && std::isfinite(nu[1][l])) ? nu[0][l] + nu[1][l] : NAN;
    double vlo[L], vhi[L];
    tm4::bound(w.gam, vlo, vhi);
    for (int l = 0; l < L; l++) w.tg_lo[l] = ctx.bad[l] ? -INFINITY : vlo[l], w.tg_hi[l] = ctx.bad[l] ? INFINITY : vhi[l];
    tm4::bound(w.r, vlo, vhi);
    for (int l = 0; l < n; l++) {
        glo[l] = vlo[l], ghi[l] = vhi[l];
        ok[l] = !ctx.bad[l] && mu[l] >= 0 && std::isfinite(mu[l]) && std::isfinite(vlo[l]) && std::isfinite(vhi[l]);
        if (pl) pl[l] = ctx.bad[l] ? -INFINITY : vlo[l] + w.r.rem[l];
    }
    if (sm) {
        for (int l = 0; l < n; l++) {
            for (int k = 0; k < 10; k++) sm[l][k] = 0;
            sm[l][10] = std::isfinite(mu[l]) ? mu[l] * h : 0.0;
        }
        for (int r = 1; r < tm4::NR; r++) {
            if ((tm4::MMASK[r] & ~w.r.mask) || tm4::MDEG[r] < w.r.lo || tm4::MDEG[r] > w.r.deg) continue;
            for (int l = 0; l < n; l++) {
                const double c = std::fabs(w.r.C[r][l]);
                if (!(c > 0)) continue;
                uint16_t m = tm4::MMASK[r];
                while (m) sm[l][__builtin_ctz(m)] += c, m &= (uint16_t)(m - 1);
            }
        }
    }
    if (getenv("UDBG"))
        for (int l = 0; l < n; l++) {
            auto pr = [&](const char *nmx, const TM &q) {
                std::fprintf(stderr, "   %-4s c0=%.4g n1=%.3g n2=%.3g n3=%.3g n4=%.3g rem=%.3g\n", nmx, q.C[0][l], q.nrm[1][l], q.nrm[2][l], q.nrm[3][l], q.nrm[4][l], q.rem[l]);
            };
            std::fprintf(stderr, "  j=%d s=%d slab [%.5f, %.5f] bad=%d nu=%.3g,%.3g r [%.4g, %.4g] gam n1=%.3g rem=%.3g r n1=%.3g\n", j, s, ul[l], uh[l], (int)ctx.bad[l], nu[0][l], nu[1][l], vlo[l], vhi[l], w.gam.nrm[1][l], w.gam.rem[l], w.r.nrm[1][l]);
            if (getenv("UDBG")[0] == '2') pr("A", w.A), pr("Bt", w.Bt), pr("Dl", w.Dl), pr("den", w.den), pr("xi", w.xi), pr("sqP", w.sqP), pr("C", w.C), pr("gam", w.gam);
        }
}

// The leaf test: true iff slabs with a positive bound cover [max(P_lo, 0), P_hi]. maxcalls: budget of uslabs calls.
// Search rules that only decide when to give up: a slab whose bound without remainder is not positive is abandoned
// (halving the slab cannot repair the polynomial part by much), and so is the whole box.
bool uclosed(UWork &w, const double lo[10], const double hi[10], int nslab, int maxcalls, int *ncalls, int maxbis) {
    if (ncalls) *ncalls = 0;
    if (!ubox(w, lo, hi)) return false;
    const double Plo = w.Plo, Phi = w.Phi;
    if (!(Phi > 0)) return false;
    const double u0 = Plo > 0 ? Plo : 0.0, u1 = Phi;
    if (!(u1 > u0)) return false;
    // initial slabs: nslab pieces, equal ratios when u0 > 0 (equal steps of sqrt(u) otherwise). The end points are
    // strictly increasing floats, the first is u0 and the last is u1, so the slabs cover [u0, u1].
    double sa[96], sb[96];
    int sd[96];
    int ns = 0;
    {
        if (nslab < 1 || nslab > 32) return false;
        double e[33];
        e[0] = u0, e[nslab] = u1;
        for (int i = 1; i < nslab; i++) {
            const double f = (double)i / nslab;
            e[i] = u0 > 0 ? u0 * std::pow(u1 / u0, f) : u1 * f * f;
        }
        for (int i = 0; i < nslab; i++)
            if (!(e[i] < e[i + 1])) return false;
        // order (search): the end slabs are the hardest, so they are popped first
        int order[32], no = 0;
        for (int a2 = 0, b2 = nslab - 1; a2 <= b2; a2++, b2--) {
            order[no++] = a2;
            if (b2 != a2) order[no++] = b2;
        }
        for (int q = nslab - 1; q >= 0; q--) sa[ns] = e[order[q]], sb[ns] = e[order[q] + 1], sd[ns] = 0, ns++;
    }
    int calls = 0;
    while (ns > 0) {
        if (calls >= maxcalls) return false;
        double ul[4], uh[4], glo[4], ghi[4], pl[4];
        bool ok[4];
        int n = 0, dep[4];
        while (n < 4 && ns > 0) ns--, ul[n] = sa[ns], uh[n] = sb[ns], dep[n] = sd[ns], n++;
        uslabs(w, n, ul, uh, glo, ghi, ok, pl, nullptr);
        calls++;
        if (ncalls) *ncalls = calls;
        for (int i = n - 1; i >= 0; i--) {
            if (ok[i] && glo[i] > 0) continue;
            if (!(pl[i] > 0) || dep[i] >= maxbis) return false;
            const double mid = 0.5 * (ul[i] + uh[i]);
            if (!(mid > ul[i] && mid < uh[i]) || ns + 2 > 96) return false;
            sa[ns] = mid, sb[ns] = uh[i], sd[ns] = dep[i] + 1, ns++;
            sa[ns] = ul[i], sb[ns] = mid, sd[ns] = dep[i] + 1, ns++;
        }
    }
    return true;
}
}  // namespace l5u

// Test entry: 1 <= n <= 4 slabs on one box. out[l] = {ok, r_lo, r_hi, gam_lo, gam_hi};
// info = {j, s, xm, h, P_lo, P_hi}.
namespace l5u {
bool utest(UWork &w, const double lo[10], const double hi[10], int n, const double ul[4], const double uh[4], double out[4][5], double info[6]) {
    if (n < 1 || n > L || !ubox(w, lo, hi)) return false;
    double glo[4], ghi[4];
    bool ok[4];
    uslabs(w, n, ul, uh, glo, ghi, ok, nullptr, nullptr);
    for (int l = 0; l < n; l++) out[l][0] = ok[l], out[l][1] = glo[l], out[l][2] = ghi[l], out[l][3] = w.tg_lo[l], out[l][4] = w.tg_hi[l];
    info[0] = w.j, info[1] = w.s, info[2] = w.xm, info[3] = w.hw, info[4] = w.Plo, info[5] = w.Phi;
    return true;
}
}  // namespace l5u
