// Port of c4_thin.lower (Level 4, R2 = 2 exactly, 6 box variables), one box per call.
// Same formulas, same order, same bad-flag bookkeeping as the Python; see c4_thin.py for the statement and
// PROOF-reduction.md ("Thin-layer bound for Level 4", Corollary TL2) for the proof.
#include "engine.hpp"

namespace l4 {

static const int TE[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static int tidx(int a, int b) {
    if (a > b) { int t = a; a = b; b = t; }
    for (int k = 0; k < 6; ++k) if (TE[k][0] == a && TE[k][1] == b) return k;
    return -1;
}
static const int FACES[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
static constexpr double H_EXACT = 0.0101;
static constexpr double CA_MIN = 0.1;

ThinOut thin_lower(const double* Dlo, const double* Dhi, int p, bool faithful) {
    ThinOut res;
    bool bad = false;
    bool ok = true;
    TM Dv[6];
    for (int k = 0; k < 6; ++k) Dv[k] = var(k, Dlo[k], Dhi[k]);
    const TM two = cst(2.0), zero = cst(0.0);
    auto d = [&](int a, int b) -> const TM& {
        if (a == b) return zero;
        if (a == 4 || b == 4) return two;
        return Dv[tidx(a, b)];
    };
    // Gram of T from vertex 0, PT, Y, P
    // G[b][a] computed as in Python equals G[a][b] bit for bit (jadd is commutative), so it is copied
    TM G[3][3];
    for (int a = 0; a < 3; ++a)
        for (int b = a; b < 3; ++b) {
            G[a][b] = jscale(jsub(jadd(d(0, a + 1), d(0, b + 1)), d(a + 1, b + 1)), 0.5);
            G[b][a] = G[a][b];
        }
    auto cof = [&](int i, int j) {
        int r[2], c[2], nr = 0, nc = 0;
        for (int k = 0; k < 3; ++k) { if (k != i) r[nr++] = k; if (k != j) c[nc++] = k; }
        TM m = jsub(jmul(G[r[0]][c[0]], G[r[1]][c[1]]), jmul(G[r[0]][c[1]], G[r[1]][c[0]]));
        return ((i + j) % 2 == 0) ? m : jneg(m);
    };
    TM adj[3][3];
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) adj[i][j] = cof(j, i);
    TM PT = jadd(jadd(jmul(G[0][0], adj[0][0]), jmul(G[0][1], adj[1][0])), jmul(G[0][2], adj[2][0]));
    TM Y;
    bool first = true;
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b) {
            TM t = jmul(jmul(G[a][a], G[b][b]), adj[a][b]);
            Y = first ? t : jadd(Y, t);
            first = false;
        }
    Y = jscale(Y, 0.25);
    TM P = jsub(jmul(PT, two), Y);

    // ---- tent term M (upper bound) ----
    TM M = cst(0.0);
    double thin_ub = 0.0, Wmax = 0.0;
    bool bad_face = false, bad_first = false;
    for (int fi = 0; fi < 4; ++fi) {
        int i = FACES[fi][0], j = FACES[fi][1], k = FACES[fi][2];
        const TM &a = d(i, j), &b = d(i, k), &c = d(j, k);
        TM f = jsub(jscale(jadd(jadd(jmul(a, b), jmul(b, c)), jmul(c, a)), 2.0),
                    jadd(jadd(jmul(a, a), jmul(b, b)), jmul(c, c)));
        TM abc = jmul(jmul(a, b), c);
        bad = false;
        // sqrt(f), 1/sA and 1/sinh are computed once and reused: the same call on the same input gives the same
        // floats and the same flag, and each reuse feeds a flag group (bad_face / bad_first) that already
        // contains that flag or is implied by it (ok1 needs both groups clear).
        bool bad_sqf = false;
        const TM sqf = jsqrt(f, bad_sqf);
        bad = bad || bad_sqf;
        double wf_hi = bhi(jscale(jmul(sqf, jrecip(abc, bad)), 2.0));
        bad_face |= bad;
        bad = false;
        TM den = jmul(PT, abc);
        TM t2 = jmul(jsub(jmul(Y, f), den), jrecip(den, bad));        // tan^2 h_F
        double tlo, thi;
        bound(t2, tlo, thi);
        bool exact = tlo > H_EXACT;
        // Fast mode skips the exact-branch work on faces that do not use it. Python computes it with the dummy
        // t2s = 1 and lets its failures clear ok1; the discarded value cannot affect the bound, so skipping is
        // sound and can only make ok1 true more often.
        const bool do_exact = exact || faithful;
        TM t2s = exact ? t2 : cst(1.0);
        TM rsinh;
        if (do_exact) rsinh = jrecip(jsqrt(jmul(t2s, jrecip(jadd(t2s, cst(1.0)), bad)), bad), bad);
        bad_first |= bad;
        bad = false;
        bad = bad || bad_sqf;
        TM face_exact = cst(0.0);
        double gsum_hi = 0.0;
        const int F[3] = {i, j, k};
        for (int ui = 0; ui < 3; ++ui) {
            int u = F[ui], v = -1, w = -1;
            for (int x = 0; x < 3; ++x) if (F[x] != u) { if (v < 0) v = F[x]; else w = F[x]; }
            TM pr = jsqrt(jmul(d(u, v), d(u, w)), bad);
            TM rp = jrecip(jscale(pr, 2.0), bad);
            TM cA = jmul(jsub(jadd(d(u, v), d(u, w)), d(v, w)), rp);     // cos A_u = sin s
            TM sA = jmul(sqf, rp);                                       // sin A_u = cos s
            double clo, chi, slo_, shi_;
            bound(cA, clo, chi);
            bound(sA, slo_, shi_);
            const TM rsA = jrecip(sA, bad);
            TM s = jatan(jmul(cA, rsA));                                 // s = pi/2 - A_u
            bad_face |= bad;
            bad = false;
            // exact branch: I / sin h
            if (do_exact) {
                TM q = jsqrt(jadd(jmul(cA, cA), t2s), bad);
                TM I = jsub(s, jmul(jmul(cA, jatan(jmul(q, rsA))), jrecip(q, bad)));
                face_exact = jadd(face_exact, jmul(I, rsinh));
            }
            bad_first |= bad;
            bad = false;
            // thin branch: upper bound of gfun(s)
            bool ca_ok = clo > CA_MIN;
            double g_form = 0.0;
            if (ca_ok) {   // Python evaluates this also with the dummy cA = 0.5, which cannot set bad; the value is discarded
                TM gf = jmul(jsub(s, jmul(cA, sA)), jrecip(jscale(jmul(cA, cA), 2.0), bad));
                g_form = bhi(gf);
            }
            double s_lo_unused, s_hi;
            atan_bounds(up(nmax(chi, 0.0) / nmax(slo_, 1e-300)), s_lo_unused, s_hi);
            bool small = (s_hi < 0.9) && (slo_ > 0);
            double om = 1.0 - s_hi * s_hi / 6.0;
            double g_small = small ? up((s_hi / 3.0) / (om * om) * (1 + 1e-12)) : PINF;
            bad_face |= bad;
            bad = false;
            gsum_hi = gsum_hi + (ca_ok ? g_form : g_small);
        }
        Wmax = nmax(Wmax, up(nmax(wf_hi, 0.0) * gsum_hi * (1 + 1e-12)));
        M = jadd(M, exact ? face_exact : cst(0.0));
        double th = nmax(thi, 0.0);
        double tb = up(std::sqrt(th * (1.0 + th)) * (1 + 1e-12)) * gsum_hi * (1 + 1e-12);
        tb = exact ? 0.0 : tb;
        ok = ok && isfin(tb);
        thin_ub = thin_ub + (isfin(tb) ? tb : 0.0);
    }
    M = jadd(M, cst(0.0, up(thin_ub * (1 + 1e-12))));          // the thin part lies in [0, thin_ub]

    const double c_lo = dn(6.0 / up(PI_HI * PI_HI)), c_hi = up(6.0 / dn(PI_LO * PI_LO));
    bad = false;
    TM term_M = jscale_iv(jmul(M, jrecip(jsqrt(Y, bad), bad)), c_lo, c_hi);
    bad_first |= bad;
    bool ok1 = ok && !bad_face && !bad_first;
    bool ok2 = !bad_face && isfin(Wmax);

    // ---- alpha terms (lower bounds; an edge whose term cannot be enclosed contributes 0) ----
    const TM c0 = cst(dn(2.0 + SQ2_LO), up(2.0 + SQ2_HI));
    const double k_lo = dn((SQ2_LO + 1.0) / 2), k_hi = up((SQ2_HI + 1.0) / 2);
    TM C = cst(0.0);
    for (int e = 0; e < 6; ++e) {
        bad = false;
        int v = TE[e][0], w = TE[e][1];
        int others[3], no = 0;
        for (int x = 0; x < 5; ++x) if (x != v && x != w) others[no++] = x;
        const TM& e2 = d(v, w);
        auto dot = [&](int pp, int qq) { return jscale(jsub(jadd(d(v, pp), d(v, qq)), d(pp, qq)), 0.5); };
        TM dw[3], m[3], sm[3];
        for (int t = 0; t < 3; ++t) dw[t] = dot(others[t], w);
        for (int t = 0; t < 3; ++t) m[t] = jsub(jmul(d(v, others[t]), e2), jmul(dw[t], dw[t]));
        for (int t = 0; t < 3; ++t) sm[t] = jsqrt(m[t], bad);
        auto Nn = [&](int x, int y) { return jsub(jmul(dot(others[x], others[y]), e2), jmul(dw[x], dw[y])); };
        // kk, ll, zz = others[0], others[1], others[2]
        TM Xi = jadd(jadd(jmul(jmul(sm[0], sm[1]), sm[2]), jmul(Nn(0, 1), sm[2])),
                     jadd(jmul(Nn(1, 2), sm[0]), jmul(Nn(0, 2), sm[1])));
        double xlo = blo(Xi);
        TM kap = jmul(e2, jrecip(Xi, bad));
        TM h = jsub(c0, jscale_iv(jsqrt(e2, bad), k_lo, k_hi));
        TM term = jmul(jmul(lpower(h, p), kap), jsub(cst(1.0), jscale(jmul(P, jmul(kap, kap)), 1.0 / 3.0)));
        bool good = !bad && (xlo > 0) && (Dhi[e] <= 8.0);
        C = jadd(C, good ? term : cst(0.0));
    }
    const double a_lo = dn(1.0 / up(6.0 * PI_HI)), a_hi = up(1.0 / dn(6.0 * PI_LO));
    TM Cs = jscale_iv(C, a_lo, a_hi);
    const double t_lo = dn(1.0 / 24.0), t_hi = up(1.0 / 24.0);
    TM Gtm = jadd(jsub(cst(t_lo, t_hi), term_M), Cs);
    double G1 = blo(Gtm);
    double wm = ok2 ? Wmax : 0.0;
    double G2 = dn(t_lo - up(c_hi * wm));
    G2 = dn(G2 + blo(Cs));
    ok1 = ok1 && isfin(G1);
    ok2 = ok2 && isfin(G2);
    res.Glo = nmax(ok1 ? G1 : NINF, ok2 ? G2 : NINF);
    res.ok = ok1 || ok2;
    bound(P, res.Plo, res.Phi);
    bound(PT, res.PTlo, res.PThi);
    return res;
}

}  // namespace l4
