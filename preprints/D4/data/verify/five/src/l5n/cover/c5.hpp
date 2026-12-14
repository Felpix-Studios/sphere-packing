// Copy of cpp/l5/cover/c5.hpp for cpp/l5n/cover (changes: include path of tm4.hpp, OPT_ALLOW_STUBS).
// Two-phase enclosure of the Level 5 score gamma_5 (p = 3) on boxes of the ten squared edge lengths, on lanes of
// four boxes. C++ port of c5_value.evaluate (reference: c5_value.py with lamp.P = 3, engine tmjet4).
//
// Phase 1: D, Gram matrix G, adjugate Q, P = det G, qR = 8 P - d^T Q d (d = diag G). Bounds of P and qR.
// Phase 2 (only if some lane is not closed as 'out' by phase 1): dihedral angles, edge weights, gamma_5.
// The engine is porter A's tm4 (cpp/l5/tm/tm4.hpp); its error model is the one of tmjet4.py.
#pragma once
#include "../../l5/tm/tm4.hpp"

namespace l5 {

inline constexpr int NE = 10;
extern const int EID[5][5];          // eid(i, j), EID[i][i] = -1
extern const int EDGES[10][2];       // EDGES5

// Option bits. The default (0) is the production setting. The REF bits reproduce c5_value.py step by step
// (used by the comparison tests only).
enum : unsigned {
    OPT_REF_BOUND = 1u,      // tmjet4.bound (t_k^2 only) instead of tm4::bound (also t_k^4, t_k^2 t_l^2)
    OPT_REF_DQD = 2u,        // the 16-term dQd of c5_value.py instead of the symmetric 10-term form
    OPT_REF_SQRT_PM = 4u,    // y = sqrt(P m) as in c5_value.py instead of sqrt(P) sqrt(m)
    OPT_ALL_PHASE2 = 8u,     // compute phase 2 even when every lane is 'out' after phase 1
    OPT_REF_GAMMA = 32u,     // the reference sum -(3/pi) Theta + (1/(12 pi)) sum_e lam_e (S_e - pi) (see phase2)
    OPT_NO_VALUE = 16u,      // cover only: no V leaf and near0 on every box (bb5_cover.run(use_value=False)), tests
    OPT_AUDIT = 64u,         // cover only: record every closed leaf (kind, box, gam_lo) for l5_leaves; changes no decision
    OPT_ALLOW_STUBS = 128u,  // cpp/l5n cover, tests only: allow native mode with stub leaf libraries (close nothing)
    // Run options of the second stage (cover-opt, NOTES-opt.md). Native mode only; all off by default.
    OPT_SKIP_P2 = 256u,      // no phase 2 on a box with Out::p2bad (decided as BAD, near0); decision order kept
    // 512 was OPT_SKIP_P2_NOW during development; removed (no gain, and it changed the box order). Refused.
    OPT_LEAF_ORDER = 1024u,  // native leaves in the order TH, F01, U01
    OPT_GRAD_FAST = 2048u,   // native leaves call fu_fast and grad_block_fast (grad-fast's first-order variant)
    OPT_P2_EARLY = 4096u,    // phase 2 stops as soon as every staged lane has BAD set (outputs NaN, bad = true)
    // Reviewer cat2: the early exit of the gradient block alone (grad_block_opt with GF_EARLY_UW, faithful Fu and
    // BAD). The closed set, the collapse set and newhi equal the faithful run on every box; only a U label can
    // become W. Unlike OPT_GRAD_FAST it cannot close a box the reference does not close.
    OPT_GRAD_EARLY = 8192u,
};

struct Out {
    double gam_lo, gam_hi, P_lo, P_hi, qR_lo, qR_hi;
    bool bad;        // BAD from recip/sqrt/atan (phase 2); a bad lane proves nothing about gamma
    bool out;        // phase 1 decision: (qR_hi < 0 and finite) or (P_hi <= 0 and finite)
    bool phase2;     // gamma bounds were computed (otherwise gam_lo = -inf, gam_hi = +inf)
    // Set by phase 1: lane l of the P model meets the BAD test of tm4::sqrt, written here with the same float
    // operations in the same order (tm4.cpp, sqrt: B = (nsum(nrm) + rem) * INFL; bad iff !(c0 > B * (1 + 1e-9))).
    // phase2 calls tm4::sqrt on an exact lane copy of this P (stage_add, tm4::copy_lane copies row 0, rem and nrm),
    // so phase 2 sets BAD on this box whenever p2bad is true. See NOTES-opt.md, item 1.
    bool p2bad;
};

// Per-thread workspace (about 4 MB). Allocate one per thread with new; never share between threads.
struct Work;
Work *new_work();
void free_work(Work *w);

// Phase 1 on n <= 4 boxes (lanes n..3 are copies of box 0): P, Q, bounds of P and qR, the 'out' flag.
void phase1(Work &w, int n, const double (*lo)[10], const double (*hi)[10], unsigned opts, Out out[4]);
// The phase-2 stage holds up to 4 boxes taken from phase-1 lanes. stage_fits: the current phase-1 models have the
// structure of the staged ones (always true in practice; if false, run phase2 first). stage_add copies lane 'lane'
// of the last phase1 into the next stage slot.
int stage_size(const Work &w);
bool stage_fits(const Work &w);
void stage_add(Work &w, int lane, const double *lo, const double *hi);
// Phase 2 on the staged boxes (slots 0 .. stage_size-1): gamma bounds and BAD per slot. Empties the stage.
void phase2(Work &w, unsigned opts, double gam_lo[4], double gam_hi[4], bool bad[4]);

// Phase 1 and phase 2 on n <= 4 boxes (phase 2 on the lanes that are not 'out', or on all with OPT_ALL_PHASE2). lo[l][k], hi[l][k]: box l, edge k. Lanes n..3 are filled with copies of box 0.
void eval(Work &w, int n, const double (*lo)[10], const double (*hi)[10], unsigned opts, Out out[4]);

// Test only: like eval with phase 2 on every lane, and returns the polynomial part and remainder of the gamma_5 model:
// C is n x 1001 (lane-major, rows in the graded order of tmjet4.MONO, rows outside the row set are 0), rem is n.
void eval_poly(Work &w, int n, const double (*lo)[10], const double (*hi)[10], unsigned opts, double *C, double *rem);

}  // namespace l5
