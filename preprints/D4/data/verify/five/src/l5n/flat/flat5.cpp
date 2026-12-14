// Port of c5_flat.evaluate and c5_flat.enclose (Level 5 flat-layer derivative Phi, edge (0, 1), u = D_01) on one
// box, on the degree-2 Taylor model engine tm2 with 10 variables.
//
// Faithful port: the same tmjet operations on the same operands in the same order as the Python, including the
// series helpers of taylor.py (tadd, tneg, tsub = tadd(a, tneg(b)), tscale, tmul with order = 1) and their None
// coefficients, the memo key of minor2 (it fixes the operand order of jmul, which is not bitwise commutative),
// and the float formulas of enclose. No square root of P is taken; the bound on E is the Python's.
// Differences from the Python (all fail closed, none on the domain the cover uses): see NOTES.md.
#include "flat5.hpp"
#include "../tm2/tm2.hpp"
#include <cmath>
#include <cstdlib>
#include <cstring>
#include <limits>

#pragma clang fp contract(off)

namespace l5n {
namespace {

using TMx = TM<10>;

// A short series in eps: [c0, c1]; has[k] == false is a None coefficient (taylor.py).
struct Ser {
    TMx v[2]{};
    bool has[2];
};

inline Ser ser1(const TMx& a) { Ser s; s.v[0] = a; s.has[0] = true; s.has[1] = false; return s; }

// taylor.tadd: y if x is None, x if y is None, else jadd(x, y)
inline Ser tadd(const Ser& a, const Ser& b) {
    Ser o;
    for (int k = 0; k < 2; ++k) {
        o.has[k] = a.has[k] || b.has[k];
        if (!a.has[k]) { if (b.has[k]) o.v[k] = b.v[k]; }
        else if (!b.has[k]) o.v[k] = a.v[k];
        else o.v[k] = jadd(a.v[k], b.v[k]);
    }
    return o;
}
inline Ser tneg(const Ser& a) {
    Ser o;
    for (int k = 0; k < 2; ++k) { o.has[k] = a.has[k]; if (a.has[k]) o.v[k] = jneg(a.v[k]); }
    return o;
}
inline Ser tsub(const Ser& a, const Ser& b) { return tadd(a, tneg(b)); }
inline Ser tscale(const Ser& a, double c) {
    Ser o;
    for (int k = 0; k < 2; ++k) { o.has[k] = a.has[k]; if (a.has[k]) o.v[k] = jscale(a.v[k], c); }
    return o;
}
// taylor.tmul(a, b, order=1): loop i over a, j over b, skip None and i + j > 1; first term stored, later added.
inline Ser tmul1(const Ser& a, const Ser& b) {
    Ser o;
    o.has[0] = o.has[1] = false;
    for (int i = 0; i < 2; ++i) {
        if (!a.has[i]) continue;
        for (int j = 0; j < 2; ++j) {
            if (!b.has[j] || i + j > 1) continue;
            TMx t = jmul(a.v[i], b.v[j]);
            const int k = i + j;
            if (!o.has[k]) { o.v[k] = t; o.has[k] = true; }
            else o.v[k] = jadd(o.v[k], t);
        }
    }
    return o;
}

const int EDGES[10][2] = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}};
// increasing pairs from {0..3} in lexicographic order, and their index
const int PAIR[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
const int PIDX[4][4] = {{-1, 0, 1, 2}, {-1, -1, 3, 4}, {-1, -1, -1, 5}, {-1, -1, -1, -1}};
inline int eid(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    for (int k = 0; k < 10; ++k) if (EDGES[k][0] == i && EDGES[k][1] == j) return k;
    return -1;
}

struct Box {           // the three backend objects returned by evaluate
    TMx main, dlam, P;
};

// c5_flat.evaluate for one box. bad: the tmjet BAD flag (set, never cleared).
void evaluate(const double* Dlo, const double* Dhi, int lp, Box& out, bool& bad) {
    TMx D[10];
    for (int k = 0; k < 10; ++k) D[k] = var<10>(k, Dlo[k], Dhi[k]);
    const TMx one = cst<10>(1.0, 1.0);
    const TMx zero = cst<10>(0.0, 0.0);
    Ser DT[10];
    for (int k = 0; k < 10; ++k) DT[k] = ser1(D[k]);
    DT[0].v[1] = one; DT[0].has[1] = true;
    Ser G[4][4];
    for (int a = 0; a < 4; ++a) {
        G[a][a] = DT[eid(0, a + 1)];
        for (int b = a + 1; b < 4; ++b)
            G[a][b] = G[b][a] = tscale(tsub(tadd(DT[eid(0, a + 1)], DT[eid(0, b + 1)]), DT[eid(a + 1, b + 1)]), 0.5);
    }
    // minor2 memo. Python key: (r, c) if r <= c else (c, r), r and c increasing pairs from {0..3} compared as
    // tuples. PIDX numbers the six pairs in lexicographic order, so comparing indices compares the tuples.
    Ser m2[6][6];
    bool m2has[6][6];
    std::memset(m2has, 0, sizeof m2has);
    auto minor2 = [&](int ra, int rb, int ca, int cb) -> const Ser& {
        int r = PIDX[ra][rb], c = PIDX[ca][cb];
        int k0 = r, k1 = c;
        if (!(r <= c)) { k0 = c; k1 = r; }
        if (!m2has[k0][k1]) {
            const int r1 = PAIR[k0][0], r2 = PAIR[k0][1], c1 = PAIR[k1][0], c2 = PAIR[k1][1];
            m2[k0][k1] = tsub(tmul1(G[r1][c1], G[r2][c2]), tmul1(G[r1][c2], G[r2][c1]));
            m2has[k0][k1] = true;
        }
        return m2[k0][k1];
    };
    Ser Q[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = i; j < 4; ++j) {
            int r[3], c[3], nr = 0, nc = 0;
            for (int k = 0; k < 4; ++k) { if (k != i) r[nr++] = k; if (k != j) c[nc++] = k; }
            Ser d = tmul1(G[r[0]][c[0]], minor2(r[1], r[2], c[1], c[2]));
            d = tsub(d, tmul1(G[r[0]][c[1]], minor2(r[1], r[2], c[0], c[2])));
            d = tadd(d, tmul1(G[r[0]][c[2]], minor2(r[1], r[2], c[0], c[1])));
            Q[i][j] = Q[j][i] = ((i + j) % 2 == 0) ? d : tneg(d);
        }
    Ser P = tmul1(G[0][0], Q[0][0]);
    for (int j = 1; j < 4; ++j) P = tadd(P, tmul1(G[0][j], Q[0][j]));
    Ser Qt[5][5];
    Ser tot;
    for (int a = 0; a < 4; ++a) {
        Ser row = Q[a][0];
        for (int b = 1; b < 4; ++b) row = tadd(row, Q[a][b]);
        Qt[0][a + 1] = Qt[a + 1][0] = tneg(row);
        tot = (a == 0) ? row : tadd(tot, row);
        for (int b = 0; b < 4; ++b) Qt[a + 1][b + 1] = Q[a][b];
    }
    Qt[0][0] = tot;
    auto c1 = [&](const Ser& t) -> const TMx& { return t.has[1] ? t.v[1] : zero; };

    TMx Tq[10];
    for (int e = 0; e < 10; ++e) {
        const int p = EDGES[e][0], q = EDGES[e][1];
        int o[3], no = 0;
        for (int k = 0; k < 5; ++k) if (k != p && k != q) o[no++] = k;
        const int a = o[0], b = o[1], c = o[2];
        const Ser &Dab = DT[eid(a, b)], &Dac = DT[eid(a, c)], &Dbc = DT[eid(b, c)];
        Ser g = tscale(tsub(tadd(Dab, Dac), Dbc), 0.5);
        Ser m = tsub(tmul1(Dab, Dac), tmul1(g, g));
        Ser W = tmul1(P, m);
        Ser x = tneg(Qt[p][q]);
        TMx num = jsub(jmul(x.v[0], c1(W)), jscale(jmul(W.v[0], c1(x)), 2.0));
        TMx den = jscale(jmul(jsqrt(m.v[0], bad), jmul(Qt[p][p].v[0], Qt[q][q].v[0])), 2.0);
        Tq[e] = jmul(num, jrecip(den, bad));
    }
    TMx Th = Tq[0];
    for (int e = 1; e < 10; ++e) Th = jadd(Th, Tq[e]);

    const double c0lo = dn(2.0 + SQ2_LO), c0hi = up(2.0 + SQ2_HI);
    const TMx c0 = cst<10>(c0lo, c0hi);
    const double k_lo = dn((SQ2_LO + 1.0) / 2), k_hi = up((SQ2_HI + 1.0) / 2);
    TMx C;
    for (int e = 0; e < 10; ++e) {
        const int i = EDGES[e][0], j = EDGES[e][1];
        TMx S;
        bool hasS = false;
        for (int f = 0; f < 10; ++f) {
            const int p = EDGES[f][0], q = EDGES[f][1];
            if (p != i && p != j && q != i && q != j) {
                if (!hasS) { S = Tq[f]; hasS = true; } else S = jadd(S, Tq[f]);
            }
        }
        TMx h = jsub(c0, jscale_iv(jsqrt(D[e], bad), k_lo, k_hi));
        TMx term = jmul(lpower(h, lp), S);
        C = (e == 0) ? term : jadd(C, term);
    }
    TMx xs = jsqrt(D[0], bad);
    TMx h01 = jsub(c0, jscale_iv(xs, k_lo, k_hi));
    out.dlam = jneg(jmul(ldpower(h01, lp), jscale_iv(jrecip(xs, bad), k_lo, k_hi)));
    const double a_lo = dn(3.0 / PI_HI), a_hi = up(3.0 / PI_LO);
    const double b_lo = dn(1.0 / up(12.0 * PI_HI)), b_hi = up(1.0 / dn(12.0 * PI_LO));
    TMx main = jsub(jscale(c1(P), 1.0 / 48.0), jscale_iv(Th, a_lo, a_hi));
    out.main = jadd(main, jscale_iv(C, b_lo, b_hi));
    out.P = P.v[0];
}

inline double npmax(double a, double b) {   // numpy.maximum: NaN in either gives NaN
    if (a != a || b != b) return std::numeric_limits<double>::quiet_NaN();
    return a > b ? a : b;
}

}  // namespace

int flat_lam_p() {
    static const int p = lam_p_env();   // tm2.hpp: "2" or "3", unset = 2, else 0
    return p;
}

FlatDetail flat_detail(const double lo[10], const double hi[10]) {
    FlatDetail r;
    const double nan = std::numeric_limits<double>::quiet_NaN();
    r.mlo = r.mhi = r.dlo = r.dhi = r.Plo = r.Phi = r.philo = r.phihi = nan;
    r.bad = true;
    const int lp = flat_lam_p();
    if (lp != 2 && lp != 3) return r;
    // Floating-point environment (round to nearest, gradual underflow): refuse to enclose anything without it.
    if (!fp_env_ok()) return r;
    // Domain checks (fail closed; the Python has none here): finite inputs, 4 <= lo <= hi <= 8 on every edge
    // (the polynomial branch of lam needs D_e <= 8; the cover works inside [4, 8]^10).
    for (int k = 0; k < 10; ++k)
        if (!(std::isfinite(lo[k]) && std::isfinite(hi[k]) && 4.0 <= lo[k] && lo[k] <= hi[k] && hi[k] <= 8.0)) return r;

    bool bad = false;
    Box box;
    evaluate(lo, hi, lp, box, bad);
    double mlo, mhi, dlo, dhi, Plo, Ph;
    bound(box.main, mlo, mhi);
    bound(box.dlam, dlo, dhi);
    bound(box.P, Plo, Ph);
    const double sq = up(std::sqrt(npmax(Ph, 0.0)));
    const double dmag = npmax(std::fabs(dlo), std::fabs(dhi));
    // E = sqrt(P) dlam (S - pi) / (12 pi), |E| <= sq dmag / 6 (c5_flat.enclose; same expression and order)
    const double eb = up(sq * dmag / 6.0 * (1 + 1e-12));
    const double e_hi = (dhi <= 0) ? 0.0 : eb;
    const double e_lo = (dlo >= 0) ? 0.0 : -eb;
    r.mlo = mlo; r.mhi = mhi; r.dlo = dlo; r.dhi = dhi; r.Plo = Plo; r.Phi = Ph;
    r.philo = dn(mlo + e_lo);
    r.phihi = up(mhi + e_hi);
    r.bad = bad;
    return r;
}

Enc flat_phi(const double lo[10], const double hi[10]) {
    FlatDetail d = flat_detail(lo, hi);
    Enc e;
    e.lo = d.philo;
    e.hi = d.phihi;
    e.bad = d.bad;
    return e;
}

}  // namespace l5n
