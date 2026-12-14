// Level 5 gradient leaf tests (agent "grad"). Faithful port of c5_eval.evaluate / enclose_tm (tmjet backend),
// c5_grad.grad10 (with PERM_IDX) and the gradient block of py_leaves (cpp/l5/cover/l5cpp.py).
// lo, hi: the ten squared edges of one box in the order of c5_value.EDGES5. See NOTES.md for the exact semantics.
#pragma once
#include "../tm2/enc.hpp"

namespace l5n {

// c5_eval.enclose_tm, 'Fu' pair and BAD (no finiteness test in bad). U01 leaf iff !bad && isfinite(lo) && hi < 0.
Enc fu(const double lo[10], const double hi[10]);

// Same as fu, through the full evaluation (all five outputs, eps order 2): the reference path for tests.
Enc fu_ref(const double lo[10], const double hi[10]);

// c5_grad.grad10. out[e].bad = BAD | !isfinite(lo) | !isfinite(hi).
void grad10(const double lo[10], const double hi[10], Enc out[10]);

// Gradient block of py_leaves: 0 none, 1 U, 2 W, 3 collapse. newhi is always written (copy of hi; on 3 the
// collapsing edges get 4.0). No width test and no U01/F01/TH test inside: the caller does them, as py_leaves.
int grad_block(const double lo[10], const double hi[10], double newhi[10]);

// Same decision, but stops evaluating edges at the first U edge (any() over edges is decided there). Run option,
// not the default path; same return value and newhi as grad_block for every input.
int grad_block_early(const double lo[10], const double hi[10], double newhi[10]);

// All outputs of enclose_tm, for tests. Index 0 Fu, 1 Fuu, 2 mix, 3 P, 4 qR.
// bad = BAD of the Python = bad_first | bad_second, where bad_second collects only the jrecip(2 sqrt(W0)) calls
// inside tsqrt(W, order=1) of the ten angle pairs (they feed Fuu only), bad_first every other BAD source.
struct EvalOut {
    double lo[5], hi[5];
    bool bad, bad_first, bad_second;
};
EvalOut enclose_tm_full(const double lo[10], const double hi[10]);

// Exponent p in use (from LAM_P, read once; 2 or 3, else 0 and every call returns bad = true).
int grad5_p();

// PERM_IDX of c5_grad: relabelled edge k of edge e is original edge PERM_IDX[e][k].
extern const int PERM_IDX[10][10];

// ---- Run options (agent grad-fast, NOTES-fast.md). Off by default; opts = 0 gives the faithful result. ----
// GF_FIRST_ORDER: skip the ten jrecip(2 sqrt(W0)) calls that feed Fuu only; Fu is the same floats, bad drops their
// BAD. GF_EARLY_UW (grad_block_opt only): stop at the first edge that gives U or W. Unknown bits fail closed.
enum : unsigned { GF_FIRST_ORDER = 1u, GF_EARLY_UW = 2u, GF_ALL = 3u };
Enc fu_opt(const double lo[10], const double hi[10], unsigned opts);
void grad10_opt(const double lo[10], const double hi[10], Enc out[10], unsigned opts);
int grad_block_opt(const double lo[10], const double hi[10], double newhi[10], unsigned opts);
// Names requested by grad-fast-tests.
Enc fu_fast(const double lo[10], const double hi[10]);                            // fu_opt(.., GF_FIRST_ORDER)
void grad10_fast(const double lo[10], const double hi[10], Enc out[10]);          // grad10_opt(.., GF_FIRST_ORDER)
int grad_block_fast(const double lo[10], const double hi[10], double newhi[10]);  // both options

}  // namespace l5n
