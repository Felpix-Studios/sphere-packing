// Faithful port of c5_eval.evaluate (tmjet backend, grad=True) and c5_eval.enclose_tm, c5_grad.grad10 and the
// gradient block of py_leaves (cpp/l5/cover/l5cpp.py). One box per call, ten variables (EDGES5 order).
//
// The eps series of taylor.py are lists [c0, c1, c2] of TMs where None is a zero coefficient. Ser below holds
// three optional TMs; every series function reproduces taylor.py including its None rules and the loop order,
// so each TM operation is the same call with the same arguments in the same order as the Python. The only
// substitution: taylor.tsub(a, b) = tadd(a, tneg(b)) computes jadd(x, jneg(y)); here jsub(x, y), which is the same
// floats bit for bit (x + (-y) == x - y in IEEE 754, and jneg keeps rem and the norms).
//
// Changes from the Python (listed in NOTES.md):
//  G1. Input check: a box with a non-finite bound, lo > hi, or a bound outside [4, 8] returns bad = true without
//      evaluation (Python evaluates it anyway). Real boxes lie in [4, 8]^10 (l5cpp._Task refuses other roots).
//  G2. LAM_P other than 2 or 3: bad = true (Python's lamp asserts at import).
//  G3. A series coefficient the Python would index but finds None (it would raise TypeError) sets bad. Not
//      reachable on finite inputs: the structure of None entries depends only on the formula, not on the box.
//  G4. jatan on a NaN centre sets bad (tm2 D3; Python raises). jrecip/jsqrt on a non-finite centre set bad
//      (tm2 D2; Python only on overflow). Both make the C++ stricter, never weaker.
#include "grad5.hpp"
#include "../tm2/tm2.hpp"

namespace l5n {

namespace {

using T = TM<10>;

const int EDGES5[10][2] = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}};
int eid(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    for (int k = 0; k < 10; ++k) if (EDGES5[k][0] == i && EDGES5[k][1] == j) return k;
    return -1;
}
// pairs (r1, r2), r1 < r2 of rows 0..3, in lexicographic order: comparing indices = comparing the tuples
const int PAIRS4[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
int pidx(int a, int b) {
    for (int k = 0; k < 6; ++k) if (PAIRS4[k][0] == a && PAIRS4[k][1] == b) return k;
    return -1;
}

struct OT {
    T t{};
    bool p = false;
};
inline OT some(const T& t) { OT o; o.t = t; o.p = true; return o; }

struct Ser {
    OT c[3];
};

struct Ctx {
    bool bad = false;         // every BAD source except the ones below
    bool bad2 = false;        // jrecip(2 sqrt(W0)) in tsqrt(W, order=1): feeds Fuu only
};

// Highest eps order kept in the series of the current evaluation: 2 (full outputs) or 1 (Fu path). Every
// coefficient of order <= MO_ is computed by the same operations either way (series arithmetic is triangular:
// coefficient k depends only on coefficients <= k, except tderiv, which the Fu path needs only at order 0).
thread_local int MO_ = 2;

Ser tadd(const Ser& a, const Ser& b) {
    Ser o;
    for (int k = 0; k <= MO_; ++k) {
        const OT &x = a.c[k], &y = b.c[k];
        if (!x.p) o.c[k] = y;
        else if (!y.p) o.c[k] = x;
        else o.c[k] = some(jadd(x.t, y.t));
    }
    return o;
}
Ser tneg(const Ser& a) {
    Ser o;
    for (int k = 0; k <= MO_; ++k) if (a.c[k].p) o.c[k] = some(jneg(a.c[k].t));
    return o;
}
Ser tsub(const Ser& a, const Ser& b) {      // tadd(a, tneg(b))
    Ser o;
    for (int k = 0; k <= MO_; ++k) {
        const OT &x = a.c[k], &y = b.c[k];
        if (!x.p) { if (y.p) o.c[k] = some(jneg(y.t)); }
        else if (!y.p) o.c[k] = x;
        else o.c[k] = some(jsub(x.t, y.t));
    }
    return o;
}
Ser tscale(const Ser& a, double c) {
    Ser o;
    for (int k = 0; k <= MO_; ++k) if (a.c[k].p) o.c[k] = some(jscale(a.c[k].t, c));
    return o;
}
Ser tmul(const Ser& a, const Ser& b, int order = 2) {
    if (order > MO_) order = MO_;
    Ser o;
    for (int i = 0; i < 3; ++i) {
        if (!a.c[i].p) continue;
        for (int j = 0; j < 3; ++j) {
            if (!b.c[j].p || i + j > order) continue;
            T t = jmul(a.c[i].t, b.c[j].t);
            o.c[i + j] = o.c[i + j].p ? some(jadd(o.c[i + j].t, t)) : some(t);
        }
    }
    return o;
}
Ser tderiv(const Ser& a) {                 // [a1, 2 a2]
    Ser o;
    o.c[0] = a.c[1];
    if (MO_ >= 2 && a.c[2].p) o.c[1] = some(jscale(a.c[2].t, 2.0));
    return o;
}
// taylor.tsqrt; badh receives the BAD of the jrecip(2 s0) call (order >= 1). need1 = false skips the order-1
// coefficient (the jrecip is still called, for its BAD flag). skiph = true (run option GF_FIRST_ORDER, only with
// need1 = false and MO_ = 1) also skips the jrecip: the order-1 coefficient is then absent and nothing reads h.
Ser tsqrt(const Ser& a, int order, Ctx& cx, bool& badh, bool need1 = true, bool skiph = false) {
    if (order > MO_) order = MO_;
    Ser o;
    if (!a.c[0].p) { cx.bad = true; return o; }                      // G3
    T s0 = jsqrt(a.c[0].t, cx.bad);
    o.c[0] = some(s0);
    if (skiph) {
        if (need1 || MO_ != 1) cx.bad = true;                        // misuse: fail closed (not reached)
        return o;
    }
    if (order >= 1) {
        T h = jrecip(jscale(s0, 2.0), badh);
        OT s1;
        if (a.c[1].p && need1) s1 = some(jmul(a.c[1].t, h));
        o.c[1] = s1;
        if (order >= 2) {
            OT r = a.c[2];
            if (s1.p) {
                T sq = jmul(s1.t, s1.t);
                r = r.p ? some(jsub(r.t, sq)) : some(jneg(sq));
            }
            if (r.p) o.c[2] = some(jmul(r.t, h));
        }
    }
    return o;
}
Ser trecip1(const Ser& b, Ctx& cx, int order = 1) {
    Ser o;
    if (!b.c[0].p) { cx.bad = true; return o; }                      // G3
    T c0 = jrecip(b.c[0].t, cx.bad);
    o.c[0] = some(c0);
    if (order >= 1 && b.c[1].p) o.c[1] = some(jneg(jmul(b.c[1].t, jmul(c0, c0))));
    return o;
}
Ser ser(const T& a) { Ser s; s.c[0] = some(a); return s; }
Ser ser2(const T& a, const T& b) { Ser s; s.c[0] = some(a); s.c[1] = some(b); return s; }
Ser trunc2(const Ser& a) { Ser s; s.c[0] = a.c[0]; s.c[1] = a.c[1]; return s; }   // a[:2]

int read_p() {
    static const int p = lam_p_env();       // read once (thread-safe initialisation)
    return p;
}

bool box_ok(const double lo[10], const double hi[10]) {
    for (int k = 0; k < 10; ++k) {
        if (!(std::isfinite(lo[k]) && std::isfinite(hi[k]))) return false;
        if (!(4.0 <= lo[k] && lo[k] <= hi[k] && hi[k] <= 8.0)) return false;
    }
    return true;
}

// c5_eval.evaluate(Dlo, Dhi, grad=True, iv=tmjet) for one box. Returns Fu, Fuu, mix, P, qR models.
// full = false (MO_ = 1): only Fu (outv[0]) and P (outv[3]); every operation that can set BAD is still done,
// and Fu and BAD are the same floats as with full = true (test_grad.py part 'fast' checks this bit for bit).
// fo = true (run option GF_FIRST_ORDER, needs full = false): also skip the ten jrecip(2 sqrt(W0)) calls; their BAD
// (bad2) is then never set. Fu is the same floats (h feeds nothing on the order-1 path). See NOTES-fast.md.
void evaluate(const double Dlo[10], const double Dhi[10], int lam_p, Ctx& cx, T outv[5], bool full, bool fo = false) {
    MO_ = full ? 2 : 1;
    const int o1 = full ? 1 : 0;          // order of the series that feed Fuu only beyond order 0
    T D[10];
    for (int k = 0; k < 10; ++k) D[k] = var<10>(k, Dlo[k], Dhi[k]);
    const T one = cst<10>(1.0, 1.0);
    Ser DT[10];
    for (int k = 0; k < 10; ++k) DT[k] = ser(D[k]);
    DT[0] = ser2(D[0], one);

    Ser G[4][4];
    for (int a = 0; a < 4; ++a) {
        G[a][a] = DT[eid(0, a + 1)];
        for (int b = a + 1; b < 4; ++b) {
            G[a][b] = tscale(tsub(tadd(DT[eid(0, a + 1)], DT[eid(0, b + 1)]), DT[eid(a + 1, b + 1)]), 0.5);
            G[b][a] = G[a][b];
        }
    }
    Ser m2[6][6];
    bool m2h[6][6] = {};
    auto minor2 = [&](int ir, int ic) -> const Ser& {       // ir, ic: indices of the row and column pairs
        int k1 = ir <= ic ? ir : ic, k2 = ir <= ic ? ic : ir;
        if (!m2h[k1][k2]) {
            int r1 = PAIRS4[k1][0], r2 = PAIRS4[k1][1], c1 = PAIRS4[k2][0], c2 = PAIRS4[k2][1];
            m2[k1][k2] = tsub(tmul(G[r1][c1], G[r2][c2]), tmul(G[r1][c2], G[r2][c1]));
            m2h[k1][k2] = true;
        }
        return m2[k1][k2];
    };
    Ser Q[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = i; j < 4; ++j) {
            int r[3], c[3], nr = 0, nc = 0;
            for (int k = 0; k < 4; ++k) { if (k != i) r[nr++] = k; if (k != j) c[nc++] = k; }
            int rp = pidx(r[1], r[2]);
            Ser d = tmul(G[r[0]][c[0]], minor2(rp, pidx(c[1], c[2])));
            d = tsub(d, tmul(G[r[0]][c[1]], minor2(rp, pidx(c[0], c[2]))));
            d = tadd(d, tmul(G[r[0]][c[2]], minor2(rp, pidx(c[0], c[1]))));
            Q[i][j] = ((i + j) % 2 == 0) ? d : tneg(d);
            Q[j][i] = Q[i][j];
        }
    Ser P = tmul(G[0][0], Q[0][0]);
    for (int j = 1; j < 4; ++j) P = tadd(P, tmul(G[0][j], Q[0][j]));

    Ser Qt[5][5];
    {
        Ser tot;
        for (int a = 0; a < 4; ++a) {
            Ser row = Q[a][0];
            for (int b = 1; b < 4; ++b) row = tadd(row, Q[a][b]);
            Qt[0][a + 1] = Qt[a + 1][0] = tneg(row);
            tot = (a == 0) ? row : tadd(tot, row);
            for (int b = 0; b < 4; ++b) Qt[a + 1][b + 1] = Q[a][b];
        }
        Qt[0][0] = tot;
    }
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            if (!G[a][a].c[0].p || !Q[a][b].c[0].p) cx.bad = true;   // G3 (never: c[0] is always present)
    if (!P.c[0].p) { cx.bad = true; return; }

    // qR = 8 P - d^T Q d (full outputs only)
    T dQd = tm_zero<10>();
    bool first = true;
    for (int a = 0; a < 4 && full; ++a)
        for (int b = 0; b < 4; ++b) {
            T t = jmul(jmul(G[a][a].c[0].t, G[b][b].c[0].t), Q[a][b].c[0].t);
            dQd = first ? t : jadd(dQd, t);
            first = false;
        }
    T qR = full ? jsub(jscale(P.c[0].t, 8.0), dQd) : dQd;

    Ser thp[10];
    T th0[10];
    for (int k = 0; k < 10; ++k) {
        int p = EDGES5[k][0], q = EDGES5[k][1];
        int o[3], no = 0;
        for (int x = 0; x < 5; ++x) if (x != p && x != q) o[no++] = x;
        const Ser &Dab = DT[eid(o[0], o[1])], &Dac = DT[eid(o[0], o[2])], &Dbc = DT[eid(o[1], o[2])];
        Ser g = tscale(tsub(tadd(Dab, Dac), Dbc), 0.5);
        Ser m = tsub(tmul(Dab, Dac), tmul(g, g));
        Ser W = tmul(P, m);
        Ser x = tneg(Qt[p][q]);
        Ser y = tsqrt(W, 1, cx, cx.bad2, full, fo && !full);   // y[1] feeds Z[1], hence Fuu only
        Ser den = tmul(Qt[p][p], Qt[q][q], o1);
        Ser Z = tscale(tmul(y, den, o1), 2.0);
        Ser num = tsub(tmul(x, tderiv(W), o1), tscale(tmul(W, tderiv(x), o1), 2.0));
        thp[k] = tmul(num, trecip1(Z, cx, o1), o1);
        if (p >= 2) {
            if (!x.c[0].p || !y.c[0].p) { cx.bad = true; return; }    // G3
            T t = jmul(x.c[0].t, jrecip(y.c[0].t, cx.bad));
            T at = jatan(t, cx.bad);
            T half_pi = cst<10>(PI_LO / 2, PI_HI / 2);
            th0[k] = jsub(half_pi, at);
        }
    }
    Ser Thp;
    for (int k = 0; k < 10; ++k) Thp = (k == 0) ? thp[k] : tadd(Thp, thp[k]);

    const T c0 = cst<10>(dn(2.0 + SQ2_LO), up(2.0 + SQ2_HI));
    const double k_lo = dn((SQ2_LO + 1.0) / 2), k_hi = up((SQ2_HI + 1.0) / 2);
    auto lam_T = [&](const Ser& DTe, int order) -> Ser {
        bool& bh = cx.bad;           // lam_T's tsqrt recip feeds Fu (lamT[1] for e = 0)
        Ser xs = tsqrt(DTe, order, cx, bh);
        Ser h;
        for (int k = 0; k < 3; ++k) if (xs.c[k].p) h.c[k] = some(jneg(jscale_iv(xs.c[k].t, k_lo, k_hi)));
        h.c[0] = some(jadd(c0, h.c[0].t));
        Ser h2 = tmul(h, h, order);
        return lam_p == 2 ? h2 : tmul(h2, h, order);
    };

    Ser Cp;
    for (int e = 0; e < 10; ++e) {
        int i = EDGES5[e][0], j = EDGES5[e][1];
        Ser Sp;
        bool firstS = true;
        for (int k = 0; k < 10; ++k) {
            int p = EDGES5[k][0], q = EDGES5[k][1];
            if (p != i && p != j && q != i && q != j) { Sp = firstS ? thp[k] : tadd(Sp, thp[k]); firstS = false; }
        }
        Ser term;
        if (e == 0) {
            Ser lamT = lam_T(DT[0], 2);
            T S0 = jadd(jadd(th0[eid(2, 3)], th0[eid(2, 4)]), th0[eid(3, 4)]);
            if (!Sp.c[0].p) { cx.bad = true; return; }                // G3
            Ser Sm = ser2(jsub(S0, cst<10>(PI_LO, PI_HI)), Sp.c[0].t);
            term = tadd(tmul(tderiv(lamT), Sm, o1), tmul(trunc2(lamT), Sp, o1));
        } else {
            Ser lam0 = lam_T(DT[e], 0);
            term = tmul(lam0, Sp, o1);
        }
        Cp = (e == 0) ? term : tadd(Cp, term);
    }

    bool badv = false;
    Ser volT = tscale(tsqrt(P, 2, cx, badv), 1.0 / 24.0);
    if (badv) cx.bad = true;
    Ser volp = tderiv(volT);
    const double a_lo = dn(3.0 / PI_HI), a_hi = up(3.0 / PI_LO);
    const double b_lo = dn(1.0 / up(12.0 * PI_HI)), b_hi = up(1.0 / dn(12.0 * PI_LO));
    T gp[2] = {tm_zero<10>(), tm_zero<10>()};
    for (int k = 0; k < (full ? 2 : 1); ++k) {
        if (!volp.c[k].p || !Thp.c[k].p || !Cp.c[k].p) { cx.bad = true; return; }   // G3
        T t = jsub(volp.c[k].t, jscale_iv(Thp.c[k].t, a_lo, a_hi));
        gp[k] = jadd(t, jscale_iv(Cp.c[k].t, b_lo, b_hi));
    }
    T mix = full ? jadd(gp[0], jscale(jmul(D[0], gp[1]), 2.0)) : gp[1];
    outv[0] = gp[0];
    outv[1] = gp[1];
    outv[2] = mix;
    outv[3] = P.c[0].t;
    outv[4] = qR;
}

EvalOut run_full(const double lo[10], const double hi[10], bool full = true, bool fo = false) {
    EvalOut r;
    for (int k = 0; k < 5; ++k) { r.lo[k] = -INFINITY; r.hi[k] = INFINITY; }
    r.bad = r.bad_first = true;
    r.bad_second = false;
    int p = read_p();
    if (p != 2 && p != 3) return r;                                  // G2
    if (!box_ok(lo, hi)) return r;                                   // G1
    if (!fp_env_ok()) return r;                                      // round to nearest, gradual underflow
    Ctx cx;
    T v[5];
    for (int k = 0; k < 5; ++k) v[k] = tm_zero<10>();
    if (fo && full) return r;                                        // misuse: fail closed (not reached)
    evaluate(lo, hi, p, cx, v, full, fo);
    for (int k = 0; k < 5; ++k) if (full || k == 0 || k == 3) bound(v[k], r.lo[k], r.hi[k]);   // fast: Fu, P only
    r.bad_first = cx.bad;
    r.bad_second = cx.bad2;
    r.bad = cx.bad || cx.bad2;
    return r;
}

}  // namespace

const int PERM_IDX[10][10] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9},
    {1, 0, 2, 3, 4, 7, 8, 5, 6, 9},
    {2, 0, 1, 3, 5, 7, 9, 4, 6, 8},
    {3, 0, 1, 2, 6, 8, 9, 4, 5, 7},
    {4, 0, 5, 6, 1, 7, 8, 2, 3, 9},
    {5, 0, 4, 6, 2, 7, 9, 1, 3, 8},
    {6, 0, 4, 5, 3, 8, 9, 1, 2, 7},
    {7, 1, 4, 8, 2, 5, 9, 0, 3, 6},
    {8, 1, 4, 7, 3, 6, 9, 0, 2, 5},
    {9, 2, 5, 7, 3, 6, 8, 0, 1, 4},
};

int grad5_p() { int p = read_p(); return (p == 2 || p == 3) ? p : 0; }

EvalOut enclose_tm_full(const double lo[10], const double hi[10]) { return run_full(lo, hi); }

Enc fu(const double lo[10], const double hi[10]) {
    EvalOut r = run_full(lo, hi, false);
    return Enc{r.lo[0], r.hi[0], r.bad};
}

Enc fu_ref(const double lo[10], const double hi[10]) {
    EvalOut r = run_full(lo, hi, true);
    return Enc{r.lo[0], r.hi[0], r.bad};
}

static Enc fu_edge(const double lo[10], const double hi[10], int e) {
    double plo[10], phi[10];
    for (int k = 0; k < 10; ++k) { plo[k] = lo[PERM_IDX[e][k]]; phi[k] = hi[PERM_IDX[e][k]]; }
    Enc g = fu(plo, phi);
    g.bad = g.bad || !std::isfinite(g.lo) || !std::isfinite(g.hi);
    return g;
}

void grad10(const double lo[10], const double hi[10], Enc out[10]) {
    for (int e = 0; e < 10; ++e) out[e] = fu_edge(lo, hi, e);
}

static int decide(const double lo[10], const double hi[10], const Enc g[10], double newhi[10]) {
    for (int k = 0; k < 10; ++k) newhi[k] = hi[k];
    bool U = false, W = false, cm[10], cany = false;
    for (int e = 0; e < 10; ++e) if (!g[e].bad && g[e].hi < 0) U = true;
    if (U) return 1;
    for (int e = 0; e < 10; ++e) {
        bool pos = !g[e].bad && g[e].lo > 0;
        if (pos && lo[e] > 4.0) W = true;
        cm[e] = pos && lo[e] == 4.0 && (hi[e] - lo[e]) > 0;
        cany = cany || cm[e];
    }
    if (W) return 2;
    if (!cany) return 0;
    for (int e = 0; e < 10; ++e) if (cm[e]) newhi[e] = 4.0;
    return 3;
}

int grad_block(const double lo[10], const double hi[10], double newhi[10]) {
    Enc g[10];
    grad10(lo, hi, g);
    return decide(lo, hi, g, newhi);
}

int grad_block_early(const double lo[10], const double hi[10], double newhi[10]) {
    Enc g[10];
    for (int e = 0; e < 10; ++e) {
        g[e] = fu_edge(lo, hi, e);
        if (!g[e].bad && g[e].hi < 0) {
            for (int k = 0; k < 10; ++k) newhi[k] = hi[k];
            return 1;
        }
    }
    return decide(lo, hi, g, newhi);
}

// ---- Run options of the next stage (agent grad-fast, NOTES-fast.md). Off by default. ----

Enc fu_opt(const double lo[10], const double hi[10], unsigned opts) {
    if (opts & ~GF_ALL) return Enc{-INFINITY, INFINITY, true};      // unknown option: fail closed
    EvalOut r = run_full(lo, hi, false, (opts & GF_FIRST_ORDER) != 0);
    return Enc{r.lo[0], r.hi[0], r.bad};
}

static Enc fu_edge_opt(const double lo[10], const double hi[10], int e, unsigned opts) {
    double plo[10], phi[10];
    for (int k = 0; k < 10; ++k) { plo[k] = lo[PERM_IDX[e][k]]; phi[k] = hi[PERM_IDX[e][k]]; }
    Enc g = fu_opt(plo, phi, opts);
    g.bad = g.bad || !std::isfinite(g.lo) || !std::isfinite(g.hi);
    return g;
}

void grad10_opt(const double lo[10], const double hi[10], Enc out[10], unsigned opts) {
    for (int e = 0; e < 10; ++e) out[e] = fu_edge_opt(lo, hi, e, opts);
}

int grad_block_opt(const double lo[10], const double hi[10], double newhi[10], unsigned opts) {
    for (int k = 0; k < 10; ++k) newhi[k] = hi[k];
    if (opts & ~GF_ALL) return 0;                                    // unknown option: split (closes nothing)
    Enc g[10];
    if (!(opts & GF_EARLY_UW)) {
        grad10_opt(lo, hi, g, opts);
        return decide(lo, hi, g, newhi);
    }
    for (int e = 0; e < 10; ++e) {
        g[e] = fu_edge_opt(lo, hi, e, opts);
        if (!g[e].bad && g[e].hi < 0) return 1;                       // U on edge e
        if (!g[e].bad && g[e].lo > 0 && lo[e] > 4.0) return 2;        // W on edge e
    }
    return decide(lo, hi, g, newhi);                                 // all ten edges: collapse or none
}

Enc fu_fast(const double lo[10], const double hi[10]) { return fu_opt(lo, hi, GF_FIRST_ORDER); }
void grad10_fast(const double lo[10], const double hi[10], Enc out[10]) { grad10_opt(lo, hi, out, GF_FIRST_ORDER); }
int grad_block_fast(const double lo[10], const double hi[10], double newhi[10]) {
    return grad_block_opt(lo, hi, newhi, GF_FIRST_ORDER | GF_EARLY_UW);
}

}  // namespace l5n
