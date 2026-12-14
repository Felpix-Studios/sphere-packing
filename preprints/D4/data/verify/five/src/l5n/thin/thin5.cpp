// Port of c5_thin.r2_lower, c5_thin.closed and c4_thin.lower with R^2 as a seventh box variable (Level 5 TH leaf).
// Started from cpp/l4/cover/thin.cpp (faithful mode only). Same formulas, same order, same bad-flag groups as the
// Python; see c4_thin.py and c5_thin.py for the statements, PROOF-reduction.md (Lemma TL, Corollary TL5) for the
// proof. Engine: cpp/l5n/tm2/tm2.hpp, TM<7> (bit-faithful port of tmjet.py with NV = 7).
//
// Differences from the Python, each without effect on the decision unless stated:
// - r2_lower rounds 8/5 down. The replay requires a bound above 1.9, where this candidate is inactive.
// - th_closed stops at the first facet that fails. Python also drops a box at its first failing facet (alive is
//   cleared and later facets only see alive boxes), so decision and gmin are the same.
// - Python raises (AssertionError in ivjet.atan_bounds) on a NaN atan argument; here the engine sets bad (jatan)
//   or atan_bounds_ref throws, which th_closed catches and turns into false. Python accepts nothing in that case
//   either (the call dies).
// - 1/sin h, 1/sin A and sqrt(f) are computed once per face / vertex and reused (as cpp/l4/cover/thin.cpp): the
//   same call on the same input gives the same floats and flag, and every reuse feeds a flag group that already
//   holds that flag or is joined with it in ok1.
#include "thin5.hpp"
#include "../tm2/tm2.hpp"
#include <cmath>
#include <exception>

namespace l5n {

namespace {

using T7 = TM<7>;

const int TE[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
int tidx(int a, int b) {
    if (a > b) { int t = a; a = b; b = t; }
    for (int k = 0; k < 6; ++k) if (TE[k][0] == a && TE[k][1] == b) return k;
    return -1;
}
const int FACES[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
constexpr double H_EXACT = 0.0101;
constexpr double CA_MIN = 0.1;

// EDGES5 = combinations(range(5), 2)
int eid5(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    static const int base[4] = {0, 4, 7, 9};
    return base[i] + (j - i - 1);
}
// c5_thin.TRI and FACET_EDGES
struct Tables {
    int tri[10][3];
    int facet[5][6];
    Tables() {
        int n = 0;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j)
                for (int k = j + 1; k < 5; ++k) { tri[n][0] = eid5(i, j); tri[n][1] = eid5(i, k); tri[n][2] = eid5(j, k); ++n; }
        for (int i = 0; i < 5; ++i) {
            int idx[4], m = 0;
            for (int k = 0; k < 5; ++k) if (k != i) idx[m++] = k;
            for (int e = 0; e < 6; ++e) facet[i][e] = eid5(idx[TE[e][0]], idx[TE[e][1]]);
        }
    }
};
const Tables TAB;

struct Out7 { double Glo; bool ok; };

// c4_thin.lower(Dlo, Dhi, R2lo, R2hi) for one box (tmjet.configure(7)); variable 6 is R^2.
Out7 lower7(const double* Dlo, const double* Dhi, double r2lo, double r2hi, int p) {
    bool bad = false;
    bool ok = true;
    T7 Dv[6];
    for (int k = 0; k < 6; ++k) Dv[k] = var<7>(k, Dlo[k], Dhi[k]);
    const T7 two = var<7>(6, r2lo, r2hi), zero = cst<7>(0.0);
    auto d = [&](int a, int b) -> const T7& {
        if (a == b) return zero;
        if (a == 4 || b == 4) return two;
        return Dv[tidx(a, b)];
    };
    // Gram of T from vertex 0; G[b][a] as computed in Python equals G[a][b] bit for bit (jadd commutes), so it is copied
    T7 G[3][3];
    for (int a = 0; a < 3; ++a)
        for (int b = a; b < 3; ++b) {
            G[a][b] = jscale(jsub(jadd(d(0, a + 1), d(0, b + 1)), d(a + 1, b + 1)), 0.5);
            G[b][a] = G[a][b];
        }
    auto cof = [&](int i, int j) {
        int r[2], c[2], nr = 0, nc = 0;
        for (int k = 0; k < 3; ++k) { if (k != i) r[nr++] = k; if (k != j) c[nc++] = k; }
        T7 m = jsub(jmul(G[r[0]][c[0]], G[r[1]][c[1]]), jmul(G[r[0]][c[1]], G[r[1]][c[0]]));
        return ((i + j) % 2 == 0) ? m : jneg(m);
    };
    T7 adj[3][3];
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) adj[i][j] = cof(j, i);
    T7 PT = jadd(jadd(jmul(G[0][0], adj[0][0]), jmul(G[0][1], adj[1][0])), jmul(G[0][2], adj[2][0]));
    T7 Y;
    bool first = true;
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b) {
            T7 t = jmul(jmul(G[a][a], G[b][b]), adj[a][b]);
            Y = first ? t : jadd(Y, t);
            first = false;
        }
    Y = jscale(Y, 0.25);
    T7 P = jsub(jmul(PT, two), Y);

    // ---- tent term M (upper bound) ----
    T7 M = cst<7>(0.0);
    double thin_ub = 0.0, Wmax = 0.0;
    bool bad_face = false, bad_first = false;
    for (int fi = 0; fi < 4; ++fi) {
        int i = FACES[fi][0], j = FACES[fi][1], k = FACES[fi][2];
        const T7 &a = d(i, j), &b = d(i, k), &c = d(j, k);
        T7 f = jsub(jscale(jadd(jadd(jmul(a, b), jmul(b, c)), jmul(c, a)), 2.0),
                    jadd(jadd(jmul(a, a), jmul(b, b)), jmul(c, c)));
        T7 abc = jmul(jmul(a, b), c);
        bad = false;
        bool bad_sqf = false;
        const T7 sqf = jsqrt(f, bad_sqf);
        bad = bad || bad_sqf;
        double wf_hi = bhi(jscale(jmul(sqf, jrecip(abc, bad)), 2.0));
        bad_face |= bad;
        bad = false;
        T7 den = jmul(PT, abc);
        T7 t2 = jmul(jsub(jmul(Y, f), den), jrecip(den, bad));        // tan^2 h_F
        double tlo, thi;
        bound(t2, tlo, thi);
        bool exact = tlo > H_EXACT;
        // Python computes the exact branch on every face (with the dummy t2s = 1 where !exact); so does this port
        const T7 one = cst<7>(1.0);
        T7 t2s = exact ? t2 : one;
        T7 rsinh = jrecip(jsqrt(jmul(t2s, jrecip(jadd(t2s, one), bad)), bad), bad);   // 1 / sin h
        bad_first |= bad;
        bad = false;
        bad = bad || bad_sqf;
        T7 face_exact = cst<7>(0.0);
        double gsum_hi = 0.0;
        const int F[3] = {i, j, k};
        for (int ui = 0; ui < 3; ++ui) {
            int u = F[ui], v = -1, w = -1;
            for (int x = 0; x < 3; ++x) if (F[x] != u) { if (v < 0) v = F[x]; else w = F[x]; }
            T7 pr = jsqrt(jmul(d(u, v), d(u, w)), bad);
            T7 rp = jrecip(jscale(pr, 2.0), bad);
            T7 cA = jmul(jsub(jadd(d(u, v), d(u, w)), d(v, w)), rp);     // cos A_u = sin s
            T7 sA = jmul(sqf, rp);                                       // sin A_u = cos s
            double clo, chi, slo_, shi_;
            bound(cA, clo, chi);
            bound(sA, slo_, shi_);
            const T7 rsA = jrecip(sA, bad);
            T7 s = jatan(jmul(cA, rsA), bad);                            // s = pi/2 - A_u
            bad_face |= bad;
            bad = false;
            // exact branch: I / sin h
            {
                T7 q = jsqrt(jadd(jmul(cA, cA), t2s), bad);
                T7 I = jsub(s, jmul(jmul(cA, jatan(jmul(q, rsA), bad)), jrecip(q, bad)));
                face_exact = jadd(face_exact, jmul(I, rsinh));
            }
            bad_first |= bad;
            bad = false;
            // thin branch: upper bound of gfun(s)
            bool ca_ok = clo > CA_MIN;
            double g_form = 0.0;
            if (ca_ok) {   // Python also evaluates this with the dummy cA = 0.5 (cannot set bad); the value is discarded
                T7 gf = jmul(jsub(s, jmul(cA, sA)), jrecip(jscale(jmul(cA, cA), 2.0), bad));
                g_form = bhi(gf);
            }
            double s_lo_unused, s_hi;
            atan_bounds_ref(up(nmax(chi, 0.0) / nmax(slo_, 1e-300)), s_lo_unused, s_hi);
            bool small = (s_hi < 0.9) && (slo_ > 0);
            double om = 1.0 - s_hi * s_hi / 6.0;
            double g_small = small ? up((s_hi / 3.0) / (om * om) * (1 + 1e-12)) : PINF;
            bad_face |= bad;
            bad = false;
            gsum_hi = gsum_hi + (ca_ok ? g_form : g_small);
        }
        Wmax = nmax(Wmax, up(nmax(wf_hi, 0.0) * gsum_hi * (1 + 1e-12)));
        M = jadd(M, exact ? face_exact : cst<7>(0.0));
        double th = nmax(thi, 0.0);
        double tb = up(std::sqrt(th * (1.0 + th)) * (1 + 1e-12)) * gsum_hi * (1 + 1e-12);
        tb = exact ? 0.0 : tb;
        ok = ok && isfin(tb);
        thin_ub = thin_ub + (isfin(tb) ? tb : 0.0);
    }
    M = jadd(M, cst<7>(0.0, up(thin_ub * (1 + 1e-12))));        // the thin part lies in [0, thin_ub]

    const double c_lo = dn(6.0 / up(PI_HI * PI_HI)), c_hi = up(6.0 / dn(PI_LO * PI_LO));
    bad = false;
    T7 term_M = jscale_iv(jmul(M, jrecip(jsqrt(Y, bad), bad)), c_lo, c_hi);
    bad_first |= bad;
    bool ok1 = ok && !bad_face && !bad_first;
    bool ok2 = !bad_face && isfin(Wmax);

    // ---- alpha terms (lower bounds; an edge whose term cannot be enclosed contributes 0) ----
    const T7 c0 = cst<7>(dn(2.0 + SQ2_LO), up(2.0 + SQ2_HI));
    const double k_lo = dn((SQ2_LO + 1.0) / 2), k_hi = up((SQ2_HI + 1.0) / 2);
    T7 C = cst<7>(0.0);
    for (int e = 0; e < 6; ++e) {
        bad = false;
        int v = TE[e][0], w = TE[e][1];
        int others[3], no = 0;
        for (int x = 0; x < 5; ++x) if (x != v && x != w) others[no++] = x;
        const T7& e2 = d(v, w);
        auto dot = [&](int pp, int qq) { return jscale(jsub(jadd(d(v, pp), d(v, qq)), d(pp, qq)), 0.5); };
        T7 dw[3], m[3], sm[3];
        for (int t = 0; t < 3; ++t) dw[t] = dot(others[t], w);
        for (int t = 0; t < 3; ++t) m[t] = jsub(jmul(d(v, others[t]), e2), jmul(dw[t], dw[t]));
        for (int t = 0; t < 3; ++t) sm[t] = jsqrt(m[t], bad);
        auto Nn = [&](int x, int y) { return jsub(jmul(dot(others[x], others[y]), e2), jmul(dw[x], dw[y])); };
        // kk, ll, zz = others[0], others[1], others[2]
        T7 Xi = jadd(jadd(jmul(jmul(sm[0], sm[1]), sm[2]), jmul(Nn(0, 1), sm[2])),
                     jadd(jmul(Nn(1, 2), sm[0]), jmul(Nn(0, 2), sm[1])));
        double xlo = blo(Xi);
        T7 kap = jmul(e2, jrecip(Xi, bad));
        T7 h = jsub(c0, jscale_iv(jsqrt(e2, bad), k_lo, k_hi));
        T7 term = jmul(jmul(lpower(h, p), kap), jsub(cst<7>(1.0), jscale(jmul(P, jmul(kap, kap)), 1.0 / 3.0)));
        bool good = !bad && (xlo > 0) && (Dhi[e] <= 8.0);
        C = jadd(C, good ? term : cst<7>(0.0));
    }
    const double a_lo = dn(1.0 / up(6.0 * PI_HI)), a_hi = up(1.0 / dn(6.0 * PI_LO));
    T7 Cs = jscale_iv(C, a_lo, a_hi);
    const double t_lo = dn(1.0 / 24.0), t_hi = up(1.0 / 24.0);
    T7 Gtm = jadd(jsub(cst<7>(t_lo, t_hi), term_M), Cs);
    double G1 = blo(Gtm);
    double wm = ok2 ? Wmax : 0.0;
    double G2 = dn(t_lo - up(c_hi * wm));
    G2 = dn(G2 + blo(Cs));
    ok1 = ok1 && isfin(G1);
    ok2 = ok2 && isfin(G2);
    Out7 res;
    res.Glo = nmax(ok1 ? G1 : NINF, ok2 ? G2 : NINF);
    res.ok = ok1 || ok2;
    return res;
}

}  // namespace

double r2_lower(const double lo[10]) {
    // np.max over the ten edges (NaN propagates), then / 4 * (1 - 1e-15)
    double mx = lo[0];
    for (int k = 1; k < 10; ++k) mx = nmax(mx, lo[k]);
    // 1.6 rounds above 8/5. Its binary64 predecessor is 8/5 - 3/(5 * 2^52).
    constexpr double simplex_lower = 0x1.9999999999999p+0;
    double r = nmax(simplex_lower, mx / 4.0 * (1 - 1e-15));
    for (int t = 0; t < 10; ++t) {
        const double a = lo[TAB.tri[t][0]], b = lo[TAB.tri[t][1]], c = lo[TAB.tri[t][2]];
        const double f = 2.0 * (a * b + b * c + c * a) - a * a - b * b - c * c;
        r = nmax(r, a * b * c / f * (1 - 1e-12));
    }
    return nmin(r, 2.0);
}

bool thin_lower7(const double D6lo[6], const double D6hi[6], double r2lo, double r2hi, int p, double *Glo) {
    if (p != 2 && p != 3) return false;
    try {
        Out7 o = lower7(D6lo, D6hi, r2lo, r2hi, p);
        if (Glo) *Glo = o.Glo;
        return o.ok;
    } catch (...) {
        if (Glo) *Glo = NINF;
        return false;
    }
}

bool th_closed_p(const double lo[10], const double hi[10], double *gmin, int p) {
    if (gmin) *gmin = NINF;
    if (p != 2 && p != 3) return false;
    if (!fp_env_ok()) return false;
    // alive = Dlo.min() >= 4 and Dlo.max() <= 8 (np.min / np.max propagate NaN, and NaN fails both tests)
    for (int k = 0; k < 10; ++k)
        if (!(lo[k] >= 4.0 && lo[k] <= 8.0)) return false;
    // Domain check, stricter than Python: hi must be a number with lo <= hi <= 8 (an inverted or NaN box is no
    // box; the cover works inside [4, 8]^10).
    for (int k = 0; k < 10; ++k)
        if (!(hi[k] >= lo[k] && hi[k] <= 8.0)) return false;
    const double R2lo = r2_lower(lo);
    double g = PINF;
    try {
        for (int fi = 0; fi < 5; ++fi) {
            double flo[6], fhi[6];
            for (int e = 0; e < 6; ++e) { flo[e] = lo[TAB.facet[fi][e]]; fhi[e] = hi[TAB.facet[fi][e]]; }
            Out7 o = lower7(flo, fhi, R2lo, 2.0, p);
            if (!(o.ok && o.Glo > 0)) return false;
            g = nmin(g, o.Glo);
        }
    } catch (...) {
        return false;
    }
    if (gmin) *gmin = g;
    return true;
}

// p = 3 only. The flat and gradient leaves read the exponent from LAM_P; refuse here unless LAM_P says 3 too, so a
// caller that forgets LAM_P cannot mix p = 3 thin leaves with p = 2 leaves of the other libraries (review-cat1).
bool th_closed(const double lo[10], const double hi[10], double *gmin) {
    if (lam_p_env() != 3) return false;
    return th_closed_p(lo, hi, gmin, 3);
}

}  // namespace l5n
