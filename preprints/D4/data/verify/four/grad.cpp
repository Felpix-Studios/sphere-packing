// Port of c4_cell.grad / c4_cell._one (Level 4, p = 2 or 3) as forward-mode Taylor series in one extra
// variable eps (order 1), with the eps^0 parts shared by the six edges.
//
// In c4_cell._one the vertices of T are relabelled so that the edge sits at (0, 1), and the series
// DT[0] = [D'_01, 1] carries eps. Every other formula is the same for any seed edge, so here the eps^0 parts are
// computed once per box (in one frame) and the eps^1 parts once per edge. The eps^1 part of a series is optional
// (None in taylor.py); the operations below reproduce taylor.tadd / tsub / tmul(order=1) / tscale including the
// None rules, so with the frame of PERMS[e] and seed (0, 1) this computes the same floats as c4_cell._one.
// With the identity frame and seed e it computes the derivative in D_e with base vertex 0 instead of base
// vertex PERMS[e][0]: another valid enclosure of the same quantity (the TM error model holds for any formula).
#include "engine.hpp"

namespace l4 {

static const int EDGES5[10][2] = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}};
static int eid(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    for (int k = 0; k < 10; ++k) if (EDGES5[k][0] == i && EDGES5[k][1] == j) return k;
    return -1;
}
static const int TEDGES[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static int tid(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    for (int k = 0; k < 6; ++k) if (TEDGES[k][0] == i && TEDGES[k][1] == j) return k;
    return -1;
}
static const int PAIRS4[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};   // row/col pairs of the 4x4 G
static int pidx(int a, int b) { return tid(a, b); }

void psi_bounds(double lo, double hi, double& plo, double& phi) {
    double a = dn(std::sqrt(dn(lo / up(8.0 - lo))));
    double alo, ahi;
    atan_bounds(a, alo, ahi);
    plo = dn(2.0 * alo);
    bool safe = hi < 7.999999;
    double den = safe ? dn(8.0 - hi) : 1.0;
    double b = up(std::sqrt(up(hi / den)));
    double blo_, bhi_;
    atan_bounds(b, blo_, bhi_);   // Python evaluates this for every box (np.where)
    phi = safe ? up(2.0 * bhi_) : PI_HI;
}

namespace {
struct OT {               // optional TM: the eps^1 coefficient of a series, p = false means None
    TM t{};
    bool p = false;
};
inline OT some(const TM& t) { OT o; o.t = t; o.p = true; return o; }
inline OT oadd(const OT& a, const OT& b) {
    if (!a.p) return b;
    if (!b.p) return a;
    return some(jadd(a.t, b.t));
}
inline OT oneg(const OT& a) { if (!a.p) return a; return some(jneg(a.t)); }
// taylor.tsub(a, b) = tadd(a, tneg(b)); jadd(x, jneg(y)) equals jsub(x, y) bit for bit
inline OT osub(const OT& a, const OT& b) {
    if (!b.p) return a;
    if (!a.p) return some(jneg(b.t));
    return some(jsub(a.t, b.t));
}
inline OT oscale(const OT& a, double c) { if (!a.p) return a; return some(jscale(a.t, c)); }
// eps^1 part of taylor.tmul(a, b, order=1): a0 b1 first, then a1 b0 added
inline OT omul1(const TM& a0, const OT& a1, const TM& b0, const OT& b1) {
    OT out;
    if (b1.p) out = some(jmul(a0, b1.t));
    if (a1.p) {
        TM t = jmul(a1.t, b0);
        out = out.p ? some(jadd(out.t, t)) : some(t);
    }
    return out;
}
}  // namespace

struct Grad::Impl {
    int p;
    double lo[6], hi[6];          // frame box
    TM Dv[6];                     // frame variables
    TM two, one, zero, c0c, pi_c, half_pi;
    double k_lo, k_hi;
    const TM* DT0[10];
    TM G0[4][4];
    TM m2_0[6][6];
    bool m2_have[6][6];
    TM Q0[4][4];
    TM P0;
    TM Qt0[5][5];
    // per pair (EDGES5 index)
    TM g0[10], mm0[10], W0[10], x0[10], rden[10];
    // per frame T edge
    TM h[6], lam[6];
    double plo[6], phi[6];
    bool badF0 = false;
    // regular part, shared
    TM sqP, rsqP;
    bool badR0 = false;
    TM th[10];
    bool th_have[10], th_bad[10];
    GradEdge finish(int e, const TM& main);
    GradEdge edge(int e, bool fast);
};

Grad::~Grad() { delete im; }

Grad::Grad(const double* Dlo, const double* Dhi, int p, const int perm_in[4]) : im(new Impl) {
    Impl& s = *im;
    s.p = p;
    int perm[4] = {0, 1, 2, 3};
    if (perm_in) for (int a = 0; a < 4; ++a) perm[a] = perm_in[a];
    // frame edge (a, b) is original edge (perm[a], perm[b]); the TM keeps its original variable index
    for (int fe = 0; fe < 6; ++fe) {
        int k = tid(perm[TEDGES[fe][0]], perm[TEDGES[fe][1]]);
        s.Dv[fe] = var(k, Dlo[k], Dhi[k]);
        s.lo[fe] = Dlo[k];
        s.hi[fe] = Dhi[k];
    }
    s.two = cst(2.0);
    s.one = cst(1.0);
    s.zero = cst(0.0);
    s.c0c = cst(dn(2.0 + SQ2_LO), up(2.0 + SQ2_HI));
    s.k_lo = dn((SQ2_LO + 1.0) / 2);
    s.k_hi = up((SQ2_HI + 1.0) / 2);
    s.pi_c = cst(PI_LO, PI_HI);
    s.half_pi = cst(PI_LO / 2, PI_HI / 2);
    for (int k = 0; k < 10; ++k) {
        int a = EDGES5[k][0], b = EDGES5[k][1];
        s.DT0[k] = (b == 4) ? &s.two : &s.Dv[tid(a, b)];
    }
    // Gram matrix of H from vertex 0 (rows: vertices 1..4)
    for (int a = 0; a < 4; ++a) {
        s.G0[a][a] = *s.DT0[eid(0, a + 1)];
        for (int b = a + 1; b < 4; ++b) {
            s.G0[a][b] = jscale(jsub(jadd(*s.DT0[eid(0, a + 1)], *s.DT0[eid(0, b + 1)]), *s.DT0[eid(a + 1, b + 1)]), 0.5);
            s.G0[b][a] = s.G0[a][b];
        }
    }
    for (int i = 0; i < 6; ++i) for (int j = 0; j < 6; ++j) s.m2_have[i][j] = false;
    auto minor0 = [&](int ir, int ic) -> const TM& {
        int k1 = ir <= ic ? ir : ic, k2 = ir <= ic ? ic : ir;
        if (!s.m2_have[k1][k2]) {
            int r1 = PAIRS4[k1][0], r2 = PAIRS4[k1][1], c1 = PAIRS4[k2][0], c2 = PAIRS4[k2][1];
            s.m2_0[k1][k2] = jsub(jmul(s.G0[r1][c1], s.G0[r2][c2]), jmul(s.G0[r1][c2], s.G0[r2][c1]));
            s.m2_have[k1][k2] = true;
        }
        return s.m2_0[k1][k2];
    };
    for (int i = 0; i < 4; ++i)
        for (int j = i; j < 4; ++j) {
            int r[3], c[3], nr = 0, nc = 0;
            for (int k = 0; k < 4; ++k) { if (k != i) r[nr++] = k; if (k != j) c[nc++] = k; }
            int rp = pidx(r[1], r[2]);
            TM d = jmul(s.G0[r[0]][c[0]], minor0(rp, pidx(c[1], c[2])));
            d = jsub(d, jmul(s.G0[r[0]][c[1]], minor0(rp, pidx(c[0], c[2]))));
            d = jadd(d, jmul(s.G0[r[0]][c[2]], minor0(rp, pidx(c[0], c[1]))));
            s.Q0[i][j] = ((i + j) % 2 == 0) ? d : jneg(d);
            s.Q0[j][i] = s.Q0[i][j];
        }
    s.P0 = jmul(s.G0[0][0], s.Q0[0][0]);
    for (int j = 1; j < 4; ++j) s.P0 = jadd(s.P0, jmul(s.G0[0][j], s.Q0[0][j]));
    {
        TM tot;
        for (int a = 0; a < 4; ++a) {
            TM row = s.Q0[a][0];
            for (int b = 1; b < 4; ++b) row = jadd(row, s.Q0[a][b]);
            s.Qt0[0][a + 1] = s.Qt0[a + 1][0] = jneg(row);
            tot = (a == 0) ? row : jadd(tot, row);
            for (int b = 0; b < 4; ++b) s.Qt0[a + 1][b + 1] = s.Q0[a][b];
        }
        s.Qt0[0][0] = tot;
    }
    bound(s.P0, P_lo, P_hi);
    bool bad = false;
    for (int k = 0; k < 10; ++k) {
        int pp = EDGES5[k][0], qq = EDGES5[k][1];
        int o[3], no = 0;
        for (int x = 0; x < 5; ++x) if (x != pp && x != qq) o[no++] = x;
        const TM &Dab = *s.DT0[eid(o[0], o[1])], &Dac = *s.DT0[eid(o[0], o[2])], &Dbc = *s.DT0[eid(o[1], o[2])];
        s.g0[k] = jscale(jsub(jadd(Dab, Dac), Dbc), 0.5);
        s.mm0[k] = jsub(jmul(Dab, Dac), jmul(s.g0[k], s.g0[k]));
        s.W0[k] = jmul(s.P0, s.mm0[k]);
        s.x0[k] = jneg(s.Qt0[pp][qq]);
        TM den = jscale(jmul(jsqrt(s.mm0[k], bad), jmul(s.Qt0[pp][pp], s.Qt0[qq][qq])), 2.0);
        s.rden[k] = jrecip(den, bad);
    }
    for (int fe = 0; fe < 6; ++fe) {
        s.h[fe] = jsub(s.c0c, jscale_iv(jsqrt(s.Dv[fe], bad), s.k_lo, s.k_hi));
        s.lam[fe] = lpower(s.h[fe], p);
        psi_bounds(s.lo[fe], nmin(s.hi[fe], 8.0), s.plo[fe], s.phi[fe]);
    }
    s.badF0 = bad;
    bool badr = false;
    s.sqP = jsqrt(s.P0, badr);
    s.rsqP = jrecip(s.sqP, badr);
    s.badR0 = badr;
    for (int k = 0; k < 10; ++k) s.th_have[k] = false;
}

GradEdge Grad::edge(int e) { return im->edge(e, false); }
GradEdge Grad::edge_fast(int e) { return im->edge(e, true); }

// fast = false: the reference formula order (taylor.py series arithmetic, as c4_cell._one in this frame).
// fast = true (identity frame in the cover): two exact shortcuts, the rest unchanged.
//  - dG/dD_e is an exact constant matrix g1 (entries 0, 1, +-1/2), so the eps^1 parts of the minors and of Q are
//    built with exact scalings jscale(X, g1_ab) instead of Taylor-model products with the constant series 1.
//  - P1 = dP/dD_e = -Qt0[i][j] for e = (i, j): Jacobi's formula dP = sum_ab Q_ab dG_ab with the g1 above gives
//    -Q_{i-1,j-1} for i >= 1 and the row sum of Q (= -Qt[0][j]) for i = 0.
// Both are exact identities, so the result encloses the same quantity; widths differ slightly.
GradEdge Grad::Impl::edge(int e, bool fast) {
    Impl& s = *this;
    const int ei = TEDGES[e][0], ej = TEDGES[e][1];
    // eps^1 parts of DT: the seed edge carries the constant 1
    OT DT1[10];
    DT1[eid(ei, ej)] = some(s.one);
    OT G1[4][4];
    double g1[4][4] = {};
    if (fast) {
        if (ei == 0) {
            int v = ej - 1;
            for (int b = 0; b < 4; ++b) g1[v][b] = g1[b][v] = 0.5;
            g1[v][v] = 1.0;
        } else {
            g1[ei - 1][ej - 1] = g1[ej - 1][ei - 1] = -0.5;
        }
    } else {
        for (int a = 0; a < 4; ++a) {
            G1[a][a] = DT1[eid(0, a + 1)];
            for (int b = a + 1; b < 4; ++b) {
                G1[a][b] = oscale(osub(oadd(DT1[eid(0, a + 1)], DT1[eid(0, b + 1)]), DT1[eid(a + 1, b + 1)]), 0.5);
                G1[b][a] = G1[a][b];
            }
        }
    }
    auto acc = [](OT& o, const TM& t) { o = o.p ? some(jadd(o.t, t)) : some(t); };
    OT m2_1[6][6];
    bool have1[6][6] = {};
    auto minor1 = [&](int ir, int ic) -> const OT& {
        int k1 = ir <= ic ? ir : ic, k2 = ir <= ic ? ic : ir;
        if (!have1[k1][k2]) {
            int r1 = PAIRS4[k1][0], r2 = PAIRS4[k1][1], c1 = PAIRS4[k2][0], c2 = PAIRS4[k2][1];
            if (fast) {
                OT o;
                if (g1[r1][c1] != 0) acc(o, jscale(s.G0[r2][c2], g1[r1][c1]));
                if (g1[r2][c2] != 0) acc(o, jscale(s.G0[r1][c1], g1[r2][c2]));
                if (g1[r1][c2] != 0) acc(o, jscale(s.G0[r2][c1], -g1[r1][c2]));
                if (g1[r2][c1] != 0) acc(o, jscale(s.G0[r1][c2], -g1[r2][c1]));
                m2_1[k1][k2] = o;
            } else {
                OT u = omul1(s.G0[r1][c1], G1[r1][c1], s.G0[r2][c2], G1[r2][c2]);
                OT v = omul1(s.G0[r1][c2], G1[r1][c2], s.G0[r2][c1], G1[r2][c1]);
                m2_1[k1][k2] = osub(u, v);
            }
            have1[k1][k2] = true;
        }
        return m2_1[k1][k2];
    };
    auto minor0 = [&](int ir, int ic) -> const TM& {
        int k1 = ir <= ic ? ir : ic, k2 = ir <= ic ? ic : ir;
        return s.m2_0[k1][k2];
    };
    OT Q1[4][4];
    for (int i = 0; i < 4; ++i)
        for (int j = i; j < 4; ++j) {
            int r[3], c[3], nr = 0, nc = 0;
            for (int k = 0; k < 4; ++k) { if (k != i) r[nr++] = k; if (k != j) c[nc++] = k; }
            int rp = pidx(r[1], r[2]);
            const int ci[3] = {pidx(c[1], c[2]), pidx(c[0], c[2]), pidx(c[0], c[1])};
            OT d;
            if (fast) {
                for (int X = 0; X < 3; ++X) {
                    const double sg = (X == 1) ? -1.0 : 1.0;
                    if (g1[r[0]][c[X]] != 0) acc(d, jscale(minor0(rp, ci[X]), sg * g1[r[0]][c[X]]));
                    const OT& mn1 = minor1(rp, ci[X]);
                    if (mn1.p) { TM t = jmul(s.G0[r[0]][c[X]], mn1.t); acc(d, sg > 0 ? t : jneg(t)); }
                }
            } else {
                d = omul1(s.G0[r[0]][c[0]], G1[r[0]][c[0]], minor0(rp, ci[0]), minor1(rp, ci[0]));
                d = osub(d, omul1(s.G0[r[0]][c[1]], G1[r[0]][c[1]], minor0(rp, ci[1]), minor1(rp, ci[1])));
                d = oadd(d, omul1(s.G0[r[0]][c[2]], G1[r[0]][c[2]], minor0(rp, ci[2]), minor1(rp, ci[2])));
            }
            Q1[i][j] = ((i + j) % 2 == 0) ? d : oneg(d);
            Q1[j][i] = Q1[i][j];
        }
    OT P1;
    if (fast) {
        P1 = some(jneg(s.Qt0[ei][ej]));
    } else {
        P1 = omul1(s.G0[0][0], G1[0][0], s.Q0[0][0], Q1[0][0]);
        for (int j = 1; j < 4; ++j) P1 = oadd(P1, omul1(s.G0[0][j], G1[0][j], s.Q0[0][j], Q1[0][j]));
    }
    OT Qt1[5][5];
    {
        OT tot;
        for (int a = 0; a < 4; ++a) {
            OT row = Q1[a][0];
            for (int b = 1; b < 4; ++b) row = oadd(row, Q1[a][b]);
            Qt1[0][a + 1] = Qt1[a + 1][0] = oneg(row);
            tot = (a == 0) ? row : oadd(tot, row);
            for (int b = 0; b < 4; ++b) Qt1[a + 1][b + 1] = Q1[a][b];
        }
        Qt1[0][0] = tot;
    }
    auto c1 = [&](const OT& t) -> const TM& { return t.p ? t.t : s.zero; };
    TM Tq[10];
    for (int k = 0; k < 10; ++k) {
        int pp = EDGES5[k][0], qq = EDGES5[k][1];
        int o[3], no = 0;
        for (int x = 0; x < 5; ++x) if (x != pp && x != qq) o[no++] = x;
        int iab = eid(o[0], o[1]), iac = eid(o[0], o[2]), ibc = eid(o[1], o[2]);
        OT g1 = oscale(osub(oadd(DT1[iab], DT1[iac]), DT1[ibc]), 0.5);
        OT m1 = osub(omul1(*s.DT0[iab], DT1[iab], *s.DT0[iac], DT1[iac]), omul1(s.g0[k], g1, s.g0[k], g1));
        OT W1 = omul1(s.P0, P1, s.mm0[k], m1);
        OT x1 = oneg(Qt1[pp][qq]);
        TM num = jsub(jmul(s.x0[k], c1(W1)), jscale(jmul(s.W0[k], c1(x1)), 2.0));
        Tq[k] = jmul(num, s.rden[k]);                // sqrt(P) d theta_pq / du
    }
    TM Th = Tq[0];
    for (int k = 1; k < 10; ++k) Th = jadd(Th, Tq[k]);
    TM C, Sch;
    bool firstC = true;
    for (int k = 0; k < 10; ++k) {
        int i = EDGES5[k][0], j = EDGES5[k][1];
        if (j == 4) continue;                        // apex edges carry no weight
        TM S;
        bool firstS = true;
        for (int q = 0; q < 10; ++q) {
            int pp = EDGES5[q][0], qq = EDGES5[q][1];
            if (pp != i && pp != j && qq != i && qq != j) { S = firstS ? Tq[q] : jadd(S, Tq[q]); firstS = false; }
        }
        int fe = tid(i, j);
        TM term = jmul(s.lam[fe], S);
        int cd[2], n = 0;
        for (int x = 0; x < 4; ++x) if (x != i && x != j) cd[n++] = x;
        TM term2 = jscale_iv(Tq[eid(cd[0], cd[1])], s.plo[fe], s.phi[fe]);
        if (firstC) { C = term; Sch = term2; firstC = false; }
        else { C = jadd(C, term); Sch = jadd(Sch, term2); }
    }
    const double a_lo = dn(3.0 / PI_HI), a_hi = up(3.0 / PI_LO);
    const double b_lo = dn(1.0 / up(12.0 * PI_HI)), b_hi = up(1.0 / dn(12.0 * PI_LO));
    const double s_lo = dn(3.0 / up(PI_HI * PI_HI)), s_hi = up(3.0 / dn(PI_LO * PI_LO));
    TM main = jsub(jscale(c1(P1), 1.0 / 48.0), jscale_iv(Th, a_lo, a_hi));
    main = jadd(main, jscale_iv(C, b_lo, b_hi));
    main = jadd(main, jscale_iv(Sch, s_lo, s_hi));
    return s.finish(e, main);
}

// dlam, the regular part (Fu) and the c4_cell.grad post-processing, given main for edge e
GradEdge Grad::Impl::finish(int e, const TM& main) {
    Impl& s = *this;
    const int p = s.p;
    bool bad = false;
    TM rxs = jrecip(jsqrt(s.Dv[e], bad), bad);       // jsqrt cannot fail on [4, 8]; its flag is in badF0 anyway
    TM dlam = jneg(jmul(ldpower(s.h[e], p), jscale_iv(rxs, s.k_lo, s.k_hi)));   // d lam_e / du
    const double b_lo = dn(1.0 / up(12.0 * PI_HI)), b_hi = up(1.0 / dn(12.0 * PI_LO));
    GradEdge out;
    out.bad_flat = s.badF0 || bad;
    // regular part: S_e - pi from the three angles at the triangles containing e
    int kl[2], n = 0;
    for (int x = 0; x < 4; ++x) if (x != TEDGES[e][0] && x != TEDGES[e][1]) kl[n++] = x;
    const int prs[3] = {eid(kl[0], kl[1]), eid(kl[0], 4), eid(kl[1], 4)};
    bool badreg = out.bad_flat || s.badR0;
    TM S01;
    for (int t = 0; t < 3; ++t) {
        int k = prs[t];
        if (!s.th_have[k]) {
            bool tb = false;
            TM y = jmul(s.sqP, jsqrt(s.mm0[k], tb));
            const TM& x = s.x0[k];
            double xc = x.c0, yc = y.c0;
            bool sel = std::fabs(xc) > yc;
            TM tt = sel ? jmul(y, jrecip(x, tb)) : jmul(x, jrecip(y, tb));
            TM at = jatan(tt);
            s.th[k] = sel ? jadd(at, xc < 0 ? s.pi_c : s.zero) : jsub(s.half_pi, at);
            s.th_bad[k] = tb;
            s.th_have[k] = true;
        }
        badreg = badreg || s.th_bad[k];
        S01 = (t == 0) ? s.th[k] : jadd(S01, s.th[k]);
    }
    TM Fu = jadd(jmul(main, s.rsqP), jscale_iv(jmul(dlam, jsub(S01, s.pi_c)), b_lo, b_hi));
    out.bad_reg = badreg;
    // c4_cell.grad post-processing
    double mlo, mhi, dlo, dhi;
    bound(main, mlo, mhi);
    bound(dlam, dlo, dhi);
    double Plo_, Phi_;
    bound(s.P0, Plo_, Phi_);
    double sq = up(std::sqrt(nmax(Phi_, 0.0)));
    double dmag = nmax(std::fabs(dlo), std::fabs(dhi));
    // E = sqrt(P) dlam (S - pi)/(12 pi), S - pi in (0, 2 pi): |E| <= sq dmag / 6, sign of dlam
    double eb = up(sq * dmag / 6.0 * (1 + 1e-12));
    double e_hi = (dhi <= 0) ? 0.0 : eb;
    double e_lo = (dlo >= 0) ? 0.0 : -eb;
    out.Phi_lo = dn(mlo + e_lo);
    out.Phi_hi = up(mhi + e_hi);
    bound(Fu, out.Fu_lo, out.Fu_hi);
    return out;
}


void grad_all(const double* Dlo, const double* Dhi, int p, GradEdge out[6]) {
    Grad g(Dlo, Dhi, p);
    for (int e = 0; e < 6; ++e) out[e] = g.edge_fast(e);
}

void grad_all_frame0(const double* Dlo, const double* Dhi, int p, GradEdge out[6]) {
    Grad g(Dlo, Dhi, p);
    for (int e = 0; e < 6; ++e) out[e] = g.edge(e);
}

void grad_all_faithful(const double* Dlo, const double* Dhi, int p, GradEdge out[6]) {
    for (int e = 0; e < 6; ++e) {
        int i = TEDGES[e][0], j = TEDGES[e][1];
        int perm[4] = {i, j, 0, 0}, n = 2;
        for (int k = 0; k < 4; ++k) if (k != i && k != j) perm[n++] = k;
        Grad g(Dlo, Dhi, p, perm);
        out[e] = g.edge(0);
    }
}

}  // namespace l4
