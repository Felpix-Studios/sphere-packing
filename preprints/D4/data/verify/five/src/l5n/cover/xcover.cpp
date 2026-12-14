#include "record.hpp"
    thread_local unsigned scale_warning=0;
// Copy of cpp/l5/cover/cover.cpp for cpp/l5n/cover (libl5ncover.dylib, C API prefix l5n_), with one new mode:
// MODE_NATIVE runs the leaf tests U01, F01, TH and the gradient block (U, W, collapse) of bb5_cover.run inside the
// search through the leaf libraries of cpp/l5n (thin, flat, grad), so no box is handed back to Python. Modes 0 to 4
// are unchanged. See NOTES-cpp.md for the exact semantics and the C API.
//
// Second stage (cover-opt, NOTES-opt.md): run options OPT_SKIP_P2 (256), OPT_LEAF_ORDER (1024), OPT_GRAD_FAST (2048),
// OPT_P2_EARLY (4096), native mode only, all off by default. With none of them set, every code path is the first
// stage's faithful native mode.
//
// Original header (cpp/l5/cover):
// Depth-first box cover of bb5_cover.run (Level 5, p = 3) with the leaves sym, out and V done natively, and a C API
// for Python (ctypes).
//
// Per box, in the order of bb5_cover.run:
//   sym  : sym_prune (when sym != 0)
//   out  : tri_prune at the lower corner, then phase 1 of c5 (qR_hi < 0 or P_hi <= 0, finite bounds)
//   V    : not BAD, finite gamma bounds, gam_lo > 0
//   hand-off : the box goes back to Python whole (with near0 and its gamma bounds) when a Python-only leaf
//          (U01, F01, TH, U, W, collapse) would be tried on it, or when it is narrower than wmin (Python then
//          applies its tests and counts it resid if they fail). MODE_FULL hands off on every trigger of bb5_cover;
//          MODE_LEAN only on boxes of width <= GRAD_WIDTH (or < wmin). Both are sound: a hand-off only gives Python
//          a box to close or split; skipping a leaf test only costs splits.
//   split: at the midpoint of the first widest edge; children (lo, mid) then (mid, hi) are pushed (bb5 order).
// Nothing is closed on a box with NaN or infinite bounds. A thread that throws sets the status of the run to
// failure and Python discards the whole run.
#include "c5.hpp"
#include "leaves.hpp"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>

namespace l5 {
extern std::atomic<long long> g_p2_calls, g_p2_allbad, g_p2_early;     // c5.cpp, test diagnostics
}

namespace {

using l5::EID;

constexpr double GRAD_WIDTH = 0.03;     // bb5_cover.GRAD_WIDTH
constexpr double TH_TRIGGER = 1.9;      // bb5_cover.TH_TRIGGER
constexpr int MAXDEPTH = 512;
constexpr unsigned OPT_STAGE2 = l5::OPT_SKIP_P2 | l5::OPT_LEAF_ORDER | l5::OPT_GRAD_FAST | l5::OPT_P2_EARLY
                                | l5::OPT_GRAD_EARLY;
// Counters per task. 0 .. 8 are bb5_cover.NAMES in order (the leaf kinds, with volumes); then the bookkeeping.
enum Kind {
    K_SYM = 0, K_OUT, K_V, K_U01, K_F01, K_TH, K_U, K_W, K_RESID,
    K_HAND, K_SPLIT, K_BOXES, K_OUT_TRI, K_OUT_TM, K_PHASE2_LANES, K_EVAL_CALLS,
    K_COLLAPSE, K_TRY_U01, K_TRY_F01, K_TRY_TH, K_TRY_GRAD, NK
};
constexpr int NVOL = 9;
enum { MODE_LEAN = 0, MODE_FULL = 1, MODE_MID = 2, MODE_MID25 = 3, MODE_MID06 = 4, MODE_NATIVE = 5 };
// Result codes of native_leaves (also returned by l5n_native_leaves).
enum { C_SPLIT = 0, C_U01, C_F01, C_TH, C_U, C_W, C_COLLAPSE, C_SMALL };
// MODE_MID (added 2026-12-02): MODE_LEAN plus the hand-off triggers of MODE_FULL on boxes at most 0.125 wide (0.25
// and 0.0625 for the two variants), and a hand-off of every such box with a BAD lane (among them every box that
// straddles P = 0, where sqrt(P) fails at any depth). Only the Python flat and thin leaves can close those; on the
// leftover boxes of the first production pass they succeeded at widths 0.0625 and 0.03125 and never at 0.125.
// A hand-off never closes a box by itself, so the rule changes cost, not rigour.

struct Box {
    int trace_id;
    double lo[10], hi[10];
    int32_t depth;      // number of splits from the task root (-1: a box of measure zero, e.g. a collapsed face)
};

struct Hand {
    Box b;
    uint8_t near0, bad;
    double gam_lo, gam_hi;
};

struct Leaf {
    Box b;
    int32_t kind;       // counter index: K_SYM .. K_RESID, or K_COLLAPSE (the whole box, before the collapse)
    double glo;         // V: gamma lower bound; U01, F01: the upper bound (< 0); TH: gmin; NaN otherwise
};

struct TaskRes {
    bool audit = false;
    std::vector<Leaf> leaves;           // only with OPT_AUDIT
    int64_t cnt[NK] = {};
    double vol[NVOL] = {};              // per leaf kind 0 .. 8 (float sums, as bb5_cover reports them)
    int64_t hist[MAXDEPTH] = {};        // leaves of kinds 0 .. 8 and collapsed boxes per depth (exact check)
    double rlo[10], rhi[10];            // bounding box of the resid leaves (+inf / -inf when there is none)
    TaskRes() {
        for (int k = 0; k < 10; k++) rlo[k] = INFINITY, rhi[k] = -INFINITY;
    }
    std::vector<Hand> hand;
    std::vector<Box> left;
    int stopped = 0;
    double secs = 0;
};

int TRI[10][3];
struct TriInit {
    TriInit() {
        int n = 0;
        for (int i = 0; i < 5; i++)
            for (int j = i + 1; j < 5; j++)
                for (int k = j + 1; k < 5; k++) {
                    TRI[n][0] = EID[i][j], TRI[n][1] = EID[i][k], TRI[n][2] = EID[j][k];
                    n++;
                }
    }
} tri_init;

inline double UP(double x) { return std::nextafter(x, INFINITY); }
inline double DN(double x) { return std::nextafter(x, -INFINITY); }

// bb5_cover.sym_prune, same float operations.
bool sym_prune(const Box &b) {
    for (int k = 1; k < 10; k++)
        if (b.hi[0] < b.lo[k]) return true;
    if (b.hi[7] < b.lo[8] || b.hi[8] < b.lo[9]) return true;
    return UP(UP(b.hi[1] + b.hi[2]) + b.hi[3]) < DN(DN(b.lo[4] + b.lo[5]) + b.lo[6]);
}

// bb5_cover.tri_prune, same float operations in the same order (numpy evaluates left to right).
bool tri_prune(const double *lo) {
    for (int t = 0; t < 10; t++) {
        double a = lo[TRI[t][0]], b = lo[TRI[t][1]], c = lo[TRI[t][2]];
        double f = 2.0 * (a * b + b * c + c * a) - a * a - b * b - c * c;
        if (a * b * c > 2.0 * f * (1 + 1e-9) + 1e-9) return true;
    }
    return false;
}

// c5_thin.r2_lower (a trigger only: it decides nothing).
double r2_lower(const double *lo) {
    double mx = lo[0];
    for (int k = 1; k < 10; k++) mx = std::max(mx, lo[k]);
    double r = std::max(1.6, mx / 4.0 * (1 - 1e-15));
    for (int t = 0; t < 10; t++) {
        double a = lo[TRI[t][0]], b = lo[TRI[t][1]], c = lo[TRI[t][2]];
        double f = 2.0 * (a * b + b * c + c * a) - a * a - b * b - c * c;
        r = std::max(r, a * b * c / f * (1 - 1e-12));
    }
    return std::min(r, 2.0);
}

double volume(const Box &b) {
    double v = 1.0;
    for (int k = 0; k < 10; k++) v *= (b.hi[k] - b.lo[k]);
    return v;
}

struct Params {
    double wmin;
    int sym, mode;
    unsigned opts;
    const volatile int32_t *stop;
};

void leaf(TaskRes &r, int kind, const Box &b, double glo = NAN) {
    if (writer) writer->add(b,48+kind);
    if (r.audit) r.leaves.push_back(Leaf{b, kind, glo});
    r.cnt[kind]++;
    if (kind < NVOL) r.vol[kind] += volume(b);
    if (b.depth >= 0) r.hist[b.depth]++;
}

// gmode: 0 grad_block (faithful), 1 grad_block_fast (OPT_GRAD_FAST), 2 grad_block_opt(GF_EARLY_UW) (OPT_GRAD_EARLY)
int grad_and_rest(const double *lo, const double *hi, double wmin, double *newhi, int64_t *tries, int gmode);

// The leaf tests of bb5_cover.run that follow the value test (py_leaves of cpp/l5/cover/l5cpp.py), on one box that
// is not sym, not out and not V. Same order and same trigger conditions:
//   U01 iff near0 and hi[0] > 6.5; F01 iff U01 was tried and failed and hi[0] > 7.5; TH iff r2_lower(lo) > TH_TRIGGER;
//   the gradient block iff the widest edge is <= GRAD_WIDTH; then resid if the widest edge is < wmin, else split.
// Acceptance rules: U01 and F01 need !bad, a finite lower bound and an upper bound < 0 (NaN fails); TH and the
// gradient block decide inside their libraries, by the rules of c5_thin.closed and py_leaves. newhi: the collapsed
// upper corner on C_COLLAPSE (checked to be a proper face of the box), else a copy of hi. val: see Leaf::glo.
// tries (may be null): the K_TRY_* counters. Throws on a NaN width or a malformed gradient block result.
//
// Run options (NOTES-opt.md):
//   OPT_LEAF_ORDER: TH (same trigger), then F01 (iff near0 and hi[0] > 7.5), then U01 (iff near0 and hi[0] > 6.5).
//     The faithful block closes the box at this stage iff U01 or (hi[0] > 7.5 and F01) or TH holds, F01 being tried
//     only after U01 failed; each test is a pure function of the box, so the reordered block closes exactly the
//     same boxes. Only the leaf label (and val, and the K_TRY_* counts) can change.
//   OPT_GRAD_FAST: fu_fast and grad_block_fast replace fu and grad_block (grad-fast's first-order variant; its
//     soundness argument is grad-fast's, NOTES-fast.md in ../grad). Same accept rules and checks here.
int native_leaves(const double *lo, const double *hi, bool near0, double wmin, double *newhi, double &val,
                  int64_t *tries, unsigned opts) {
    for (int k = 0; k < 10; k++) newhi[k] = hi[k];
    val = NAN;
    const bool todo = near0 && hi[0] > 6.5;
    const bool gfast = (opts & l5::OPT_GRAD_FAST) != 0;
    const int gmode = gfast ? 1 : ((opts & l5::OPT_GRAD_EARLY) ? 2 : 0);
    if (opts & l5::OPT_LEAF_ORDER) {
        if (l5n::r2_lower(lo) > TH_TRIGGER) {
            if (tries) tries[K_TRY_TH]++;
            double g = NAN;
            if (l5n::th_closed(lo, hi, &g)) {
                val = g;
                return C_TH;
            }
        }
        if (todo && hi[0] > 7.5) {
            if (tries) tries[K_TRY_F01]++;
            l5n::Enc f = l5n::flat_phi(lo, hi);
            if (!f.bad && std::isfinite(f.lo) && f.hi < 0) {
                val = f.hi;
                return C_F01;
            }
        }
        if (todo) {
            if (tries) tries[K_TRY_U01]++;
            l5n::Enc e = gfast ? l5n::fu_fast(lo, hi) : l5n::fu(lo, hi);
            if (!e.bad && std::isfinite(e.lo) && e.hi < 0) {
                val = e.hi;
                return C_U01;
            }
        }
        return grad_and_rest(lo, hi, wmin, newhi, tries, gmode);
    }
    if (todo) {
        if (tries) tries[K_TRY_U01]++;
        l5n::Enc e = gfast ? l5n::fu_fast(lo, hi) : l5n::fu(lo, hi);
        if (!e.bad && std::isfinite(e.lo) && e.hi < 0) {
            val = e.hi;
            return C_U01;
        }
        if (hi[0] > 7.5) {
            if (tries) tries[K_TRY_F01]++;
            l5n::Enc f = l5n::flat_phi(lo, hi);
            if (!f.bad && std::isfinite(f.lo) && f.hi < 0) {
                val = f.hi;
                return C_F01;
            }
        }
    }
    if (l5n::r2_lower(lo) > TH_TRIGGER) {
        if (tries) tries[K_TRY_TH]++;
        double g = NAN;
        if (l5n::th_closed(lo, hi, &g)) {
            val = g;
            return C_TH;
        }
    }
    return grad_and_rest(lo, hi, wmin, newhi, tries, gmode);
}

// The part of native_leaves after TH: the gradient block, then small or split (shared by both leaf orders).
int grad_and_rest(const double *lo, const double *hi, double wmin, double *newhi, int64_t *tries, int gmode) {
    double wmax = -INFINITY;
    for (int k = 0; k < 10; k++) {
        double wk = hi[k] - lo[k];
        if (!(wk == wk)) throw 2;            // numpy max would give NaN; fail closed
        wmax = std::max(wmax, wk);
    }
    if (wmax <= GRAD_WIDTH) {
        if (tries) tries[K_TRY_GRAD]++;
        double nh[10];
        int g = gmode == 1 ? l5n::grad_block_fast(lo, hi, nh)
                : gmode == 2 ? l5n::grad_block_opt(lo, hi, nh, 2u /* GF_EARLY_UW */) : l5n::grad_block(lo, hi, nh);
        if (g == 1) return C_U;
        if (g == 2) return C_W;
        if (g == 3) {
            // a collapse must replace hi[k] by lo[k] = 4.0 < hi[k] on at least one edge and change nothing else
            int changed = 0;
            for (int k = 0; k < 10; k++) {
                if (nh[k] == hi[k]) continue;
                if (!(nh[k] == 4.0 && lo[k] == 4.0 && hi[k] > 4.0)) throw 2;
                changed++;
            }
            if (changed == 0) throw 2;
            for (int k = 0; k < 10; k++) newhi[k] = nh[k];
            return C_COLLAPSE;
        }
        if (g != 0) throw 2;
    }
    return wmax < wmin ? C_SMALL : C_SPLIT;
}

// Decision for a box whose phase 2 ran: V, hand-off, or split (children pushed on the stack).
void decide(TaskRes &r, const Params &prm, const Box &b, double glo, double ghi, bool bad, std::vector<Box> &stack) {
    if (prm.opts & l5::OPT_NO_VALUE) {         // bb5_cover.run(use_value=False): no V leaf, near0 everywhere
        glo = -INFINITY, ghi = -INFINITY, bad = true;
    }
    if (!bad && std::isfinite(glo) && std::isfinite(ghi) && glo > 0) {
        leaf(r, K_V, b, glo);
        return;
    }
    bool near0 = bad || (glo + ghi < 0.04);
    double wmax = 0;
    int ax = 0;
    bool nan = false;
    for (int k = 0; k < 10; k++) {
        double wk = b.hi[k] - b.lo[k];
        if (!(wk == wk)) nan = true;
        if (wk > wmax) wmax = wk, ax = k;     // first maximal edge (numpy argmax)
    }
    bool hand = nan || wmax <= GRAD_WIDTH || wmax < prm.wmin;
    if (!hand && prm.mode == MODE_FULL) hand = (near0 && b.hi[0] > 6.5) || r2_lower(b.lo) > TH_TRIGGER;
    if (!hand && prm.mode >= MODE_MID) {
        const double hw = prm.mode == MODE_MID ? 0.125 : prm.mode == MODE_MID25 ? 0.25 : 0.0625;
        hand = wmax <= hw && (bad || (near0 && b.hi[0] > 6.5) || r2_lower(b.lo) > TH_TRIGGER);
    }
    if (prm.mode == MODE_NATIVE) {
        double nh[10], val;
        int c = native_leaves(b.lo, b.hi, near0, prm.wmin, nh, val, r.cnt, prm.opts);
        static const int KIND[8] = {-1, K_U01, K_F01, K_TH, K_U, K_W, -1, K_RESID};
        if (c == C_COLLAPSE) {
            // the box minus its face is closed (case W); the face goes on as a box of measure zero (depth -1)
            if (r.audit) r.leaves.push_back(Leaf{b, K_COLLAPSE, NAN});
            r.cnt[K_COLLAPSE]++;
            if (b.depth >= 0) r.hist[b.depth]++;
            Box f = b;
            for (int k = 0; k < 10; k++) f.hi[k] = nh[k];
            f.depth = -1;
            stack.push_back(f);
            return;
        }
        if (c == C_SMALL) {
            for (int k = 0; k < 10; k++) r.rlo[k] = std::min(r.rlo[k], b.lo[k]), r.rhi[k] = std::max(r.rhi[k], b.hi[k]);
        }
        if (c != C_SPLIT) {
            leaf(r, KIND[c], b, val);
            return;
        }
        hand = false;                        // split below (ax: first widest edge, as _process_hands_chunk)
    }
    if (hand) {
        Hand h;
        h.b = b, h.near0 = near0, h.bad = bad, h.gam_lo = glo, h.gam_hi = ghi;
        r.hand.push_back(h);
        r.cnt[K_HAND]++;
        return;
    }
    if (b.depth + 1 >= MAXDEPTH) throw 2;
    r.cnt[K_SPLIT]++;
    double mid = 0.5 * (b.lo[ax] + b.hi[ax]);
    Box c1 = b, c2 = b;
    if (writer){ c1.trace_id=writer->add(b,97+ax); c2.trace_id=c1.trace_id+1; }
    c1.hi[ax] = mid, c2.lo[ax] = mid;
    c1.depth = c2.depth = b.depth < 0 ? -1 : b.depth + 1;
    stack.push_back(c1);
    stack.push_back(c2);
}

// Depth-first loop. Phase 1 runs on lanes of 4 boxes that survive sym and tri_prune; the boxes it does not close
// as 'out' are gathered lane by lane into the phase-2 stage, which runs when 4 boxes are staged (or when nothing
// else is left). Every box popped is counted once (as bb5_cover counts boxes).
void run_task(l5::Work &w, const Params &prm, const Box *roots, int64_t nroots, int64_t cap, TaskRes &r) {
    std::vector<Box> stack;
    stack.reserve(4096);
    r.audit = (prm.opts & l5::OPT_AUDIT) != 0;
    for (int64_t i = 0; i < nroots; i++) stack.push_back(roots[i]);
    Box buf[4], sbox[4];
    double lo[4][10], hi[4][10];
    l5::Out out[4];
    int64_t nb = 0;
    unsigned iter = 0;
    // The decision stage: vs boxes sbox[0 .. vs-1] in order. A box with sskip set (OPT_SKIP_P2 only) holds a slot
    // but is not in the phase-2 stage of c5; the others are, in the same order. Without OPT_SKIP_P2 no slot is
    // skipped and vs == stage_size(w) at all times, so this is the first stage's loop. With OPT_SKIP_P2 the slots
    // fill and flush at exactly the same moments as without it, so every box is decided at the same point of the
    // run and its children are pushed in the same order: the run visits the same boxes in the same order.
    bool sskip[4] = {};
    int vs = 0;
    const bool skip_keep = (prm.opts & l5::OPT_SKIP_P2) != 0;
    auto flush = [&]() {
        const int nv = vs;
        if (nv == 0) return;
        const int m = l5::stage_size(w);
        double glo[4], ghi[4];
        bool bad[4];
        if (m) {
            l5::phase2(w, prm.opts, glo, ghi, bad);
            r.cnt[K_PHASE2_LANES] += m;
        }
        vs = 0;
        int j = 0;
        for (int i = 0; i < nv; i++) {
            if (sskip[i]) {
                // phase 2 would set BAD on this box (Out::p2bad); decide reads only bad (V needs !bad, near0 = bad)
                decide(r, prm, sbox[i], NAN, NAN, true, stack);
            } else {
                decide(r, prm, sbox[i], glo[j], ghi[j], bad[j], stack);
                j++;
            }
        }
        if (j != m) throw 2;                  // the stage and the slots disagree: a bug, fail the run
    };
    for (;;) {
        if (prm.stop && (++iter & 63) == 0 && *prm.stop) {
            r.stopped = 1;
            break;
        }
        int n = 0;
        while (n < 4 && !stack.empty() && nb < cap) {
            Box b = stack.back();
            stack.pop_back();
            nb++;
            if (prm.sym && sym_prune(b)) {
                leaf(r, K_SYM, b);
                continue;
            }
            if (tri_prune(b.lo)) {
                leaf(r, K_OUT, b);
                r.cnt[K_OUT_TRI]++;
                continue;
            }
            buf[n++] = b;
        }
        if (n == 0) {
            if (vs == 0) break;
            flush();                          // may push children: the loop goes on
            continue;
        }
        for (int l = 0; l < n; l++)
            for (int k = 0; k < 10; k++) lo[l][k] = buf[l].lo[k], hi[l][k] = buf[l].hi[k];
        l5::phase1(w, n, lo, hi, prm.opts, out);
        r.cnt[K_EVAL_CALLS]++;
        for (int l = 0; l < n; l++) {
            if (out[l].out) {
                leaf(r, K_OUT, buf[l]);
                r.cnt[K_OUT_TM]++;
                continue;
            }
            if (!l5::stage_fits(w)) flush();
            const bool sk = skip_keep && out[l].p2bad;
            sbox[vs] = buf[l];
            sskip[vs] = sk;
            if (!sk) l5::stage_add(w, l, lo[l], hi[l]);
            vs++;
            if (vs == 4) flush();
        }
    }
    if (r.stopped) {
        // boxes in the stage were counted but not decided: they go back as unfinished (the run is discarded anyway)
        int m = l5::stage_size(w);
        for (int i = 0; i < vs; i++) stack.push_back(sbox[i]);
        vs = 0;
        double g0[4], g1[4];
        bool bd[4];
        if (m) l5::phase2(w, prm.opts, g0, g1, bd);       // empties the stage for the next task
    }
    r.cnt[K_BOXES] = nb;
    r.left.assign(stack.begin(), stack.end());
}

struct Run {
    std::vector<TaskRes> res;
    std::atomic<int> status{0};
};

}  // namespace

// The error model of the engine (RND, INFL, nextafter steps) assumes IEEE binary64 with round to nearest and gradual
// underflow. The library never changes the rounding mode. This check (the one of cpp/verify3/kernel/bern3.cpp)
// refuses to run in an inherited environment that breaks the assumption. It runs in the calling thread and in every
// worker thread, because the floating-point environment is per thread. Volatile operands stop constant folding.
static bool fp_env_ok() {
    volatile double one = 1.0, half_ulp = 0x1p-53, above = 0x1.0000000000001p-53;
    volatile double a = one + half_ulp;                 // tie: rounds to even, 1.0
    volatile double b = one + above;                    // just above the tie: rounds up to 1 + 2^-52
    volatile double c = -one - half_ulp;                // tie, negative side: -1.0
    volatile double d = -one - above;                   // -(1 + 2^-52)
    if (!(a == 1.0 && b == 1.0 + 0x1p-52 && c == -1.0 && d == -(1.0 + 0x1p-52))) return false;
    volatile double tiny = 0x1p-1022, two = 2.0;
    volatile double e = tiny / two;                     // subnormal, must not flush to 0
    volatile double eta = 0x1p-1074;
    volatile double f = eta + eta;                      // subnormal sum, must not read as 0
    return e == 0x1p-1023 && e > 0.0 && f == 0x1p-1073;
}


#include "xdrive.hpp"
