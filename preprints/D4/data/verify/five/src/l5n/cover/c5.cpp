// Port of c5_value.evaluate (p = 3) on porter A's tm4 engine. See c5.hpp.
//
// Differences from c5_value.py, each a change of formula with the same mathematical value (so the enclosure stays
// rigorous under the tmjet4 error model, which bounds every op it performs):
//  (1) dQd = sum_a Gaa^2 Qaa + 2 sum_{a<b} Gaa Gbb Qab. The reference sums the 16 terms Gaa Gbb Qab over all (a, b);
//      Q is symmetric (Q[a][b] and Q[b][a] are the same model in the reference too), so the two sums are equal as
//      functions. The factor 2 is applied with tm4::scale, which charges its rounding to rem.
//  (2) y_pq = sqrt(P) sqrt(m_pq) instead of sqrt(P m_pq). On a lane that is not BAD, tm4::sqrt proved P > 0 and
//      m_pq > 0 on the whole box (it sets BAD otherwise), and there sqrt(P) sqrt(m) = sqrt(P m). sqrt(P) is needed for
//      the volume term anyway; sqrt(m) is a three-variable model (35 rows).
//  (3) phase 2 runs only on boxes that phase 1 did not close: their P and Q lanes are copied exactly into a stage of 4.
//  (4) the final sum is rewritten (see the comment in phase2): same function, fewer dense operations.
// The OPT_REF_* bits switch (1), (2), (4) back, and bound() back to tmjet4.bound, for the comparison tests.
// Stage 2 (cover-opt, NOTES-opt.md): phase1 also sets Out::p2bad (the BAD test of tm4::sqrt on P, same floats), and
// OPT_P2_EARLY lets phase2 stop once every staged lane is BAD. Neither changes any bound or BAD flag.
#include "c5.hpp"
#include <cmath>
#include <cstring>
#include <atomic>
#include <new>

namespace l5 {

// Diagnostics for the stage-2 tests (relaxed atomics; they decide nothing): phase-2 calls, calls with every staged
// lane BAD at the end, and calls stopped early by OPT_P2_EARLY.
std::atomic<long long> g_p2_calls{0}, g_p2_allbad{0}, g_p2_early{0};

using tm4::TM;
using tm4::L;

const int EDGES[10][2] = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}};
const int EID[5][5] = {{-1, 0, 1, 2, 3}, {0, -1, 4, 5, 6}, {1, 4, -1, 7, 8}, {2, 5, 7, -1, 9}, {3, 6, 8, 9, -1}};

// pair index of (x, y), x < y in 0..3: (0,1)0 (0,2)1 (0,3)2 (1,2)3 (1,3)4 (2,3)5
static const int PIDX[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
static const int PAIR[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};

struct Work {
    TM D[10];
    TM Goff[6];          // G[a][b], a < b, pair index
    TM m2[6][6];         // minor2 cache, canonical key (row pair, col pair) with row pair <= col pair
    bool m2ok[6][6];
    TM Q[10];            // Q[a][b], a <= b, index QI[a][b]
    TM Qt0[4];           // Qt[0][a+1] = -(sum_b Q[a][b])
    TM P, qR, dQd, sqP;
    // phase-2 stage: the phase-1 models P and Q of up to four boxes that were not closed as 'out', gathered lane by
    // lane from one or more phase-1 batches (lane copies are exact), and their boxes
    TM SP, SQ[10];
    double slo[4][10], shi[4][10];
    int sn = 0;
    TM t1, t2, t3, t4;
    // phase 2
    TM th[10];
    TM g, m, sqm, y, x, num, den, rden, t, at, sel1, sel2;
    TM Theta, C, S, sD, h, h2, h3, term, gam;
    TM pi_c, half_pi, zero, c0, twelve, A3;
    TM H3[10], Wm, Ws, cpq[10], K, Lsum, c12;     // production form of the weight sum (see phase2)
    bool consts_ok = false;
};

static int QI[4][4];
static struct QIInit {
    QIInit() {
        int n = 0;
        for (int a = 0; a < 4; a++)
            for (int b = a; b < 4; b++) QI[a][b] = QI[b][a] = n++;
    }
} qi_init;

Work *new_work() { return new Work(); }
void free_work(Work *w) { delete w; }

static inline const TM &G(const Work &w, int a, int b) {
    if (a == b) return w.D[EID[0][a + 1]];
    return w.Goff[a < b ? PIDX[a][b] : PIDX[b][a]];
}

// c5_value.minor2(r, c) with r = (r1, r2), c = (c1, c2); key = (r, c) if r <= c else (c, r) (tuple order).
static const TM &minor2(Work &w, int r1, int r2, int c1, int c2) {
    int rp = PIDX[r1][r2], cp = PIDX[c1][c2];
    // tuple comparison of (r1, r2) and (c1, c2) equals comparison of the pair indices (lexicographic numbering)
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

static void bnd(const TM &a, double lo[L], double hi[L], unsigned opts) {
    if (opts & OPT_REF_BOUND)
        tm4::bound_ref(a, lo, hi);
    else
        tm4::bound(a, lo, hi);
}

static bool same_meta(const TM &a, const TM &b) { return a.mask == b.mask && a.lo == b.lo && a.deg == b.deg; }

// Exact copy of lane la of a into lane lo of o (porter A's tm4::copy_lane: row 0 and the row set, rem, nrm). The
// caller gives o the (mask, lo, deg) of a first (set_meta_from on the first lane of a stage); a mismatch is a bug and
// throws, which fails the whole run.
static void lane_copy(TM &o, int lo, const TM &a, int la) {
    if (!tm4::copy_lane(o, lo, a, la)) throw 3;
}

static void set_meta_from(TM &o, const TM &a) { o.mask = a.mask, o.lo = a.lo, o.deg = a.deg; }

int stage_size(const Work &w) { return w.sn; }

bool stage_fits(const Work &w) {
    if (w.sn == 0) return true;
    if (!same_meta(w.SP, w.P)) return false;
    for (int k = 0; k < 10; k++)
        if (!same_meta(w.SQ[k], w.Q[k])) return false;
    return true;
}

void stage_add(Work &w, int lane, const double *lo, const double *hi) {
    int s = w.sn;
    if (s == 0) {
        set_meta_from(w.SP, w.P);
        for (int k = 0; k < 10; k++) set_meta_from(w.SQ[k], w.Q[k]);
    }
    lane_copy(w.SP, s, w.P, lane);
    for (int k = 0; k < 10; k++) lane_copy(w.SQ[k], s, w.Q[k], lane);
    for (int k = 0; k < 10; k++) w.slo[s][k] = lo[k], w.shi[s][k] = hi[k];
    w.sn = s + 1;
}

void phase1(Work &w, int n, const double (*lo)[10], const double (*hi)[10], unsigned opts, Out out[4]) {
    double vlo[L], vhi[L];
    if (!w.consts_ok) {
        tm4::cnst(w.pi_c, tm4::PI_LO, tm4::PI_HI);
        tm4::cnst(w.half_pi, tm4::PI_LO / 2, tm4::PI_HI / 2);
        tm4::cnst(w.zero, 0.0, 0.0);
        tm4::cnst(w.c0, tm4::dn(2.0 + tm4::SQ2_LO), tm4::up(2.0 + tm4::SQ2_HI));
        tm4::cnst(w.twelve, 12.0, 12.0);
        tm4::cnst(w.A3, tm4::dn(3.0 / tm4::PI_HI), tm4::up(3.0 / tm4::PI_LO));
        tm4::cnst(w.c12, tm4::dn(1.0 / 12.0), tm4::up(1.0 / 12.0));
        w.consts_ok = true;
    }
    for (int k = 0; k < 10; k++) {
        for (int l = 0; l < L; l++) {
            int s = l < n ? l : 0;
            vlo[l] = lo[s][k];
            vhi[l] = hi[s][k];
        }
        tm4::var(w.D[k], k, vlo, vhi);
    }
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
    tm4::mul(w.P, G(w, 0, 0), w.Q[QI[0][0]]);
    for (int j = 1; j < 4; j++) {
        tm4::mul(w.t3, G(w, 0, j), w.Q[QI[0][j]]);
        tm4::add(w.P, w.P, w.t3);
    }
    if (opts & OPT_REF_DQD) {
        bool first = true;
        for (int a = 0; a < 4; a++)
            for (int b = 0; b < 4; b++) {
                tm4::mul(w.t1, G(w, a, a), G(w, b, b));
                tm4::mul(w.t2, w.t1, w.Q[QI[a][b]]);
                if (first) tm4::copy(w.dQd, w.t2), first = false;
                else tm4::add(w.dQd, w.dQd, w.t2);
            }
    } else {
        bool first = true;
        for (int a = 0; a < 4; a++)
            for (int b = a; b < 4; b++) {
                if (a == b) tm4::sqr(w.t1, G(w, a, a));
                else tm4::mul(w.t1, G(w, a, a), G(w, b, b));
                tm4::mul(w.t2, w.t1, w.Q[QI[a][b]]);
                if (a != b) tm4::scale(w.t2, w.t2, 2.0);
                if (first) tm4::copy(w.dQd, w.t2), first = false;
                else tm4::add(w.dQd, w.dQd, w.t2);
            }
    }
    tm4::scale(w.qR, w.P, 8.0);
    tm4::sub(w.qR, w.qR, w.dQd);
    double Plo[L], Phi[L], qlo[L], qhi[L];
    bnd(w.P, Plo, Phi, opts);
    bnd(w.qR, qlo, qhi, opts);
    for (int l = 0; l < L; l++) {
        Out &o = out[l];
        o.P_lo = Plo[l], o.P_hi = Phi[l], o.qR_lo = qlo[l], o.qR_hi = qhi[l];
        o.out = (qhi[l] < 0 && std::isfinite(qhi[l])) || (Phi[l] <= 0 && std::isfinite(Phi[l]));
        {
            // the BAD test of tm4::sqrt on lane l of P (same expression, same order; see Out::p2bad)
            const double B = ((((w.P.nrm[1][l] + w.P.nrm[2][l]) + w.P.nrm[3][l]) + w.P.nrm[4][l]) + w.P.rem[l]) * tm4::INFL;
            o.p2bad = !(w.P.C[0][l] > B * (1.0 + 1e-9));
        }
        o.bad = false;
        o.phase2 = false;
        o.gam_lo = -INFINITY, o.gam_hi = INFINITY;
    }
}

void phase2(Work &w, unsigned opts, double gam_lo[4], double gam_hi[4], bool bad[4]) {
    const int n = w.sn;
    if (n == 0) return;
    for (int s = n; s < L; s++) {           // unused lanes: copies of lane 0
        lane_copy(w.SP, s, w.SP, 0);
        for (int k = 0; k < 10; k++) lane_copy(w.SQ[k], s, w.SQ[k], 0);
        for (int k = 0; k < 10; k++) w.slo[s][k] = w.slo[0][k], w.shi[s][k] = w.shi[0][k];
    }
    for (int k = 0; k < 10; k++) {
        double vlo[L], vhi[L];
        for (int l = 0; l < L; l++) vlo[l] = w.slo[l][k], vhi[l] = w.shi[l][k];
        tm4::var(w.D[k], k, vlo, vhi);
    }
    const TM &P = w.SP;
    const TM *Q = w.SQ;
    tm4::Ctx ctx;
    ctx.reset();
    for (int a = 0; a < 4; a++) {           // Qt[0][a+1] = -(Q[a][0] + Q[a][1] + Q[a][2] + Q[a][3])
        TM &o = w.Qt0[a];
        tm4::add(o, Q[QI[a][0]], Q[QI[a][1]]);
        tm4::add(o, o, Q[QI[a][2]]);
        tm4::add(o, o, Q[QI[a][3]]);
        tm4::neg(o, o);
    }
    tm4::sqrt(ctx, w.sqP, P);
    // OPT_P2_EARLY: ctx.bad is only ever set, never cleared, so once every staged lane has BAD the final BAD flags
    // are all true whatever follows. The caller (native mode only) then reads nothing but bad. Lanes n..3 are
    // copies of lane 0 and are ignored.
    const bool early = (opts & OPT_P2_EARLY) != 0;
    auto all_bad = [&]() {
        for (int l = 0; l < n; l++)
            if (!ctx.bad[l]) return false;
        return true;
    };
    auto stop_bad = [&]() {
        for (int l = 0; l < n; l++) gam_lo[l] = NAN, gam_hi[l] = NAN, bad[l] = true;
        w.sn = 0;
        g_p2_early.fetch_add(1, std::memory_order_relaxed);
        g_p2_allbad.fetch_add(1, std::memory_order_relaxed);
    };
    g_p2_calls.fetch_add(1, std::memory_order_relaxed);
    if (early && all_bad()) {
        stop_bad();
        return;
    }
    const double k_lo = tm4::dn((tm4::SQ2_LO + 1.0) / 2), k_hi = tm4::up((tm4::SQ2_HI + 1.0) / 2);
    const double a_lo = tm4::dn(3.0 / tm4::PI_HI), a_hi = tm4::up(3.0 / tm4::PI_LO);
    const double b_lo = tm4::dn(1.0 / tm4::up(12.0 * tm4::PI_HI)), b_hi = tm4::up(1.0 / tm4::dn(12.0 * tm4::PI_LO));
    const bool ref_sum = opts & OPT_REF_GAMMA;
    // Production form of the angle and weight sums. lam_e = h_e^3 (one-variable models). For a pair pq let T_pq be the
    // complementary triangle, W_pq = sum of lam_e over the three edges of T_pq, U_pq = W_pq / (12 pi) - 3/pi. On each
    // lane theta_pq = s_pq at_pq + c_pq with s = +1, c in {0, pi} where sel, and s = -1, c = pi/2 elsewhere. Then
    //   sum_e lam_e S_e = sum_pq theta_pq W_pq      (S_e = sum of theta_pq over the pairs pq disjoint from e),
    // and the reference sum vol + 12 - (3/pi) Theta + (1/(12 pi)) sum_e lam_e (S_e - pi) equals, as a function,
    //   vol + 12 + sum_pq at_pq (s_pq U_pq) + sum_e lam_e (K_e / (12 pi) - 1/12) - (3/pi) sum_pq c_pq,
    // with K_e = sum of c_pq over the three pairs pq with e in T_pq. (Expand theta U = s at U + c U, then
    // sum_pq c_pq W_pq = sum_e lam_e K_e, and (1/(12 pi)) sum_e lam_e pi = (1/12) sum_e lam_e.)
    // s_pq U_pq is a three-variable model (its sign is a per-lane where of U and -U), so each pair costs one
    // three-variable-by-dense product and one dense addition; the K_e, c_pq terms are degree-0 or one-variable models.
    // Constants 1/(12 pi), 3/pi, 1/12 enter as enclosing intervals (scale_iv, cnst). Every step is an engine op that
    // charges its rounding and truncation to the remainder. OPT_REF_GAMMA switches back to the reference order.
    bool first_term = true;
    if (!ref_sum) {
        for (int e = 0; e < 10; e++) {
            tm4::sqrt(ctx, w.sD, w.D[e]);
            tm4::scale_iv(w.sD, w.sD, k_lo, k_hi);
            tm4::sub(w.h, w.c0, w.sD);
            tm4::mul(w.h2, w.h, w.h);      // lamp.power, P = 3: mul(mul(h, h), h)
            tm4::mul(w.H3[e], w.h2, w.h);
        }
    }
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
        tm4::mul(w.t2, w.g, w.g);          // the reference uses jmul(g, g)
        tm4::sub(w.m, w.t1, w.t2);
        if (opts & OPT_REF_SQRT_PM) {
            tm4::mul(w.t1, P, w.m);
            tm4::sqrt(ctx, w.y, w.t1);
        } else {
            tm4::sqrt(ctx, w.sqm, w.m);
            tm4::mul(w.y, w.sqP, w.sqm);
        }
        // x = -Qt[p][q]
        const TM &Qtpq = p == 0 ? w.Qt0[q - 1] : Q[QI[p - 1][q - 1]];
        tm4::neg(w.x, Qtpq);
        bool sel[L], neg0[L];
        for (int l = 0; l < L; l++) {
            double x0 = tm4::centre(w.x, l), y0 = tm4::centre(w.y, l);
            sel[l] = std::fabs(x0) > y0;
            neg0[l] = x0 < 0;
        }
        tm4::where(w.num, sel, w.y, w.x);
        tm4::where(w.den, sel, w.x, w.y);
        tm4::recip(ctx, w.rden, w.den);
        tm4::mul(w.t, w.num, w.rden);
        tm4::atan(ctx, w.at, w.t);
        if (early && all_bad()) {
            stop_bad();
            return;
        }
        if (ref_sum) {
            tm4::where(w.sel1, neg0, w.pi_c, w.zero);
            tm4::add(w.sel1, w.at, w.sel1);
            tm4::sub(w.sel2, w.half_pi, w.at);
            tm4::where(w.th[e], sel, w.sel1, w.sel2);
            continue;
        }
        // c_pq per lane: pi or 0 (by the sign of x0) where sel, pi/2 elsewhere
        tm4::where(w.sel1, neg0, w.pi_c, w.zero);
        tm4::where(w.cpq[e], sel, w.sel1, w.half_pi);
        // s_pq U_pq, three-variable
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
    if (!ref_sum) {
        // sum_e lam_e (K_e / (12 pi) - 1/12), one-variable terms
        for (int e = 0; e < 10; e++) {
            int i = EDGES[e][0], j = EDGES[e][1];
            bool first = true;
            for (int f = 0; f < 10; f++) {
                int p = EDGES[f][0], q = EDGES[f][1];
                if (p != i && p != j && q != i && q != j) {          // e lies in T_pq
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
        // (3/pi) sum_pq c_pq, degree 0
        tm4::copy(w.K, w.cpq[0]);
        for (int f = 1; f < 10; f++) tm4::add(w.K, w.K, w.cpq[f]);
        tm4::scale_iv(w.K, w.K, a_lo, a_hi);
        // gam = sqrt(P)/24 + 12 + sum_pq at_pq s_pq U_pq + sum_e lam_e (K_e/(12 pi) - 1/12) - (3/pi) sum_pq c_pq
        // 1/24 is not a double: it enters as an enclosing interval
        tm4::scale_iv(w.gam, w.sqP, tm4::dn(1.0 / 24.0), tm4::up(1.0 / 24.0));
        tm4::add(w.gam, w.gam, w.twelve);
        tm4::add(w.gam, w.gam, w.C);
        tm4::add(w.gam, w.gam, w.Lsum);
        tm4::sub(w.gam, w.gam, w.K);
    } else {
        tm4::copy(w.Theta, w.th[0]);
        for (int e = 1; e < 10; e++) tm4::add(w.Theta, w.Theta, w.th[e]);
        for (int e = 0; e < 10; e++) {
            int i = EDGES[e][0], j = EDGES[e][1];
            bool first = true;
            for (int f = 0; f < 10; f++) {
                int p = EDGES[f][0], q = EDGES[f][1];
                if (p != i && p != j && q != i && q != j) {
                    if (first) tm4::copy(w.S, w.th[f]), first = false;
                    else tm4::add(w.S, w.S, w.th[f]);
                }
            }
            tm4::sqrt(ctx, w.sD, w.D[e]);
            tm4::scale_iv(w.sD, w.sD, k_lo, k_hi);
            tm4::sub(w.h, w.c0, w.sD);
            tm4::mul(w.h2, w.h, w.h);      // lamp.power, P = 3: mul(mul(h, h), h)
            tm4::mul(w.h3, w.h2, w.h);
            tm4::sub(w.S, w.S, w.pi_c);
            tm4::mul(w.term, w.h3, w.S);
            if (e == 0) tm4::copy(w.C, w.term);
            else tm4::add(w.C, w.C, w.term);
        }
        // gam = sqrt(P)/24 + 12 - (3/pi) Theta + (1/(12 pi)) C
        // Reference order: scale by the double 1.0/24.0, as c5_value.py does. The double differs from 1/24 by at most
        // 2^-53 relative; with the rounding of each product that is below 2.3e-16 times the coefficient norm, and
        // tm4::scale charges RND = 4e-15 times that norm to the remainder.
        tm4::scale(w.gam, w.sqP, 1.0 / 24.0);
        tm4::add(w.gam, w.gam, w.twelve);
        tm4::scale_iv(w.t1, w.Theta, a_lo, a_hi);
        tm4::sub(w.gam, w.gam, w.t1);
        tm4::scale_iv(w.t1, w.C, b_lo, b_hi);
        tm4::add(w.gam, w.gam, w.t1);
    }
    double glo[L], ghi[L];
    bnd(w.gam, glo, ghi, opts);
    bool ab = true;
    for (int l = 0; l < n; l++) {
        gam_lo[l] = glo[l], gam_hi[l] = ghi[l];
        bad[l] = ctx.bad[l] != 0;
        ab = ab && bad[l];
    }
    if (ab) g_p2_allbad.fetch_add(1, std::memory_order_relaxed);
    w.sn = 0;
}

void eval(Work &w, int n, const double (*lo)[10], const double (*hi)[10], unsigned opts, Out out[4]) {
    phase1(w, n, lo, hi, opts, out);
    w.sn = 0;
    int lane_of[4], m = 0;
    for (int l = 0; l < n; l++)
        if (!out[l].out || (opts & OPT_ALL_PHASE2)) {
            stage_add(w, l, lo[l], hi[l]);
            lane_of[m++] = l;
        }
    if (m == 0) return;
    double glo[4], ghi[4];
    bool bad[4];
    phase2(w, opts, glo, ghi, bad);
    for (int i = 0; i < m; i++) {
        Out &o = out[lane_of[i]];
        o.gam_lo = glo[i], o.gam_hi = ghi[i], o.bad = bad[i], o.phase2 = true;
    }
}

void eval_poly(Work &w, int n, const double (*lo)[10], const double (*hi)[10], unsigned opts, double *C, double *rem) {
    Out out[4];
    eval(w, n, lo, hi, opts | OPT_ALL_PHASE2, out);
    const TM &g = w.gam;
    for (int l = 0; l < n; l++) {
        for (int r = 0; r < tm4::NR; r++) {
            const bool in = r == 0 || (((tm4::MMASK[r] & ~g.mask) == 0) && tm4::MDEG[r] >= g.lo && tm4::MDEG[r] <= g.deg);
            C[(size_t)l * tm4::NR + r] = in ? g.C[r][l] : 0.0;
        }
        rem[l] = g.rem[l];
    }
}

}  // namespace l5

// Step 3 speed-up: read-only accessors appended to c5.cpp by step3-speedup/build.py. They compute nothing that any
// enclosure uses. They only read finished models to guide the choice of split axis, which is unverified search data.
namespace l5 {
static void x_smear(const TM &a, int l, double s[10], double *c0, double *rem) {
    for (int k = 0; k < 10; k++) s[k] = 0;
    for (int r = 1; r < tm4::NR; r++) {
        if ((tm4::MMASK[r] & ~a.mask) || tm4::MDEG[r] < a.lo || tm4::MDEG[r] > a.deg) continue;
        const double c = std::fabs(a.C[r][l]);
        if (!(c > 0)) continue;
        uint16_t m = tm4::MMASK[r];
        while (m) {
            s[__builtin_ctz(m)] += c;
            m &= (uint16_t)(m - 1);
        }
    }
    if (c0) *c0 = a.C[0][l];
    if (rem) *rem = a.rem[l];
}
void x_smear_gam(const Work &w, int slot, double s[10], double *c0, double *rem) { x_smear(w.gam, slot, s, c0, rem); }
void x_smear_qR(const Work &w, int lane, double s[10], double *c0, double *rem) { x_smear(w.qR, lane, s, c0, rem); }
void x_smear_P(const Work &w, int lane, double s[10], double *c0, double *rem) { x_smear(w.P, lane, s, c0, rem); }
}  // namespace l5

// ---- Leaf VQ (trusted). ----
// Domain D5 has P > 0 and circumradius R < sqrt2, hence qR = 8P - dQd = 4P(2 - R^2) > 0. If, on a box whose phase-2
// lane is not BAD, the model of gam - mu qR has a positive finite lower bound for some finite mu >= 0, then at every
// point of the box in D5: gam > mu qR >= 0. mu = 0 is the V leaf. The choice of mu is search data.
// x_stage_qR copies lane 'lane' of the phase-1 qR model into slot 'slot' (exact lane copy, tm4::copy_lane). Call it
// with the same (slot, lane) pairs as stage_add, before the next phase1. x_vq then uses only engine ops, which charge
// their rounding to the remainder: scale (per-lane mu), sub, bound.
namespace l5 {
struct XVQ {
    TM Q, t, r;
    int n = 0;
};
static XVQ &xvq() {
    static thread_local XVQ *p = new XVQ();
    return *p;
}
void x_stage_qR(const Work &w, int slot, int lane) {
    XVQ &x = xvq();
    if (slot == 0) set_meta_from(x.Q, w.qR);
    else if (!same_meta(x.Q, w.qR)) throw 3;
    lane_copy(x.Q, slot, w.qR, lane);
    x.n = slot + 1;
}
// n staged slots. lo, hi: bounds of gam - mu[l] qR on slot l. Call after phase2 on the same staged boxes.
void x_vq(const Work &w, int n, const double mu[4], double lo[4], double hi[4]) {
    XVQ &x = xvq();
    if (n != x.n || n < 1 || n > L) throw 3;
    double m[L];
    for (int l = 0; l < L; l++) {
        const int s = l < n ? l : 0;
        if (l >= n) lane_copy(x.Q, l, x.Q, 0);
        m[l] = mu[s];
        if (!(m[l] >= 0 && std::isfinite(m[l]))) throw 3;
    }
    tm4::scale(x.t, x.Q, m);
    tm4::sub(x.r, w.gam, x.t);
    double blo[L], bhi[L];
    tm4::bound(x.r, blo, bhi);
    for (int l = 0; l < n; l++) lo[l] = blo[l], hi[l] = bhi[l];
}
// Search data: constant, linear coefficients, sum of |higher coefficients| + remainder.
static void x_lin(const TM &a, int l, double *c0, double lin[10], double *high) {
    *c0 = a.C[0][l];
    double h = a.rem[l];
    for (int k = 0; k < 10; k++) lin[k] = 0;
    for (int r = 1; r < tm4::NR; r++) {
        if ((tm4::MMASK[r] & ~a.mask) || tm4::MDEG[r] < a.lo || tm4::MDEG[r] > a.deg) continue;
        if (r <= 10) lin[r - 1] = a.C[r][l];
        else h += std::fabs(a.C[r][l]);
    }
    *high = h;
}
void x_lin_gam(const Work &w, int slot, double *c0, double lin[10], double *high) { x_lin(w.gam, slot, c0, lin, high); }
void x_lin_Q(int slot, double *c0, double lin[10], double *high) { x_lin(xvq().Q, slot, c0, lin, high); }
void x_smear_vq(int slot, double s[10]) { x_smear(xvq().r, slot, s, nullptr, nullptr); }
}  // namespace l5
