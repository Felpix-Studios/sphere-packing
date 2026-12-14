// Degree-4 Taylor models in 10 box variables on lanes of L = 4 boxes. C++ port of tmjet4.py (with tm4.c).
//
// A model represents, for each lane l, a function f on a box by
//     f(c + r t) in  sum over monomials m of degree <= 4 of C[m][l] t^m  +  [-rem[l], rem[l]],   t in [-1, 1]^10.
// Rows are the 1001 monomials in the graded order of tmjet4.MONO (degree 0, 1, ..., 4; lexicographic inside a degree).
//
// Sparsity. A model carries (mask, lo, deg): the row set R(mask, lo, deg) is the monomials that use only variables
// in mask and have degree in [lo, deg]. Rows outside R are exactly zero by definition and are NEVER read; their
// storage may hold anything. Row 0 is the exception: it is always stored (it holds 0 when lo > 0).
// Every op computes its output row set from the inputs, so sparse models (one variable: 5 rows; three variables:
// 35 rows) are handled by the same functions: mul() picks a product table for the two masks and degree ranges.
//
// Remainder charges (preprint, Sections 10.2 to 10.4). RND pays for
// coefficient rounding. INFL covers relative losses in computing the charges.
// The scale guards bound amplification of absolute losses before the next
// update adds TINY = 2^-250. A failed guard invalidates the computation.
// Failed unary tests set ctx.bad[l]. Discard that lane's result.
// bound() uses t_k^2, t_k^4, t_k^2 t_l^2 in [0, 1]; bound_ref() is tmjet4.bound exactly (t_k^2 only).
//
// Aliasing: elementwise ops (add, sub, neg, scale, scale_iv, where, copy) allow o to alias an input.
// mul, sqr, recip, sqrt, atan require o to be distinct from every input.
// Thread safety: all ops are reentrant; product tables are built per thread on first use (thread_local cache), and
// recip/sqrt/atan use a per-thread scratch block of 4 models (allocated once per thread, 132 KB).
#pragma once
#include <cstdint>

namespace tm4 {

inline constexpr int NV = 10, K = 4, NR = 1001, L = 4;
inline constexpr int ROWSTART[6] = {0, 1, 11, 66, 286, 1001};
inline constexpr double RND = 4e-15;
inline constexpr double INFL = 1.0 + 1e-10;
inline constexpr double TINY = 0x1p-250;
inline constexpr uint16_t FULL = (1u << NV) - 1;

struct alignas(64) TM {
    double C[NR][L];          // coefficients; only rows in R(mask, lo, deg) and row 0 are meaningful
    double rem[L];            // remainder bound, >= 0 (or inf/nan: then nothing is proved)
    double nrm[K + 1][L];     // nrm[0] = |C[0]|, nrm[k] = sum of |C[r]| over the rows of degree k (sequential)
    uint16_t mask;            // variables the polynomial part may depend on
    int8_t lo, deg;           // lowest and highest degree that may be nonzero (lo = deg + 1 or 5: zero polynomial)
};

// BAD flags per lane. The caller resets them (reset()) and reads them after an evaluation.
struct Ctx {
    uint8_t bad[L];
    void reset() { for (int l = 0; l < L; l++) bad[l] = 0; }
};

// Monomial data (graded order).
extern const uint16_t *MMASK;    // MMASK[r]: variables used by row r
extern const int8_t *MDEG;       // MDEG[r]: degree of row r
extern const int8_t (*MEXP)[NV]; // MEXP[r][k]: exponent of variable k in row r
void init();                     // builds the monomial tables; called automatically, idempotent, thread safe

// Constructors.
void var(TM &o, int k, const double lo[L], const double hi[L]);   // tmjet4.var: centre c, radius up(max(c-lo, hi-c))
void cnst(TM &o, const double clo[L], const double chi[L]);       // tmjet4.const
void cnst(TM &o, double clo, double chi);
void copy(TM &o, const TM &a);
// Copies lane la of a into lane lo of o (coefficients of row 0 and of the row set, rem, nrm). Both models must have
// the same (mask, lo, deg); otherwise nothing is copied and false is returned (the other lanes of o would otherwise
// get rows that were never written). o may be a.
bool copy_lane(TM &o, int lo, const TM &a, int la);

// Elementwise.
void add(TM &o, const TM &a, const TM &b);                  // tmjet4.jadd
void sub(TM &o, const TM &a, const TM &b);                  // tmjet4.jsub
void neg(TM &o, const TM &a);                               // tmjet4.jneg (exact)
void scale(TM &o, const TM &a, const double c[L]);          // tmjet4.jscale, per-lane float c
void scale(TM &o, const TM &a, double c);
void scale_iv(TM &o, const TM &a, double clo, double chi);  // tmjet4.jscale_iv, constant known to lie in [clo, chi]
void where(TM &o, const bool sel[L], const TM &a, const TM &b);   // per lane: a where sel else b

// Products (gathered per target monomial; one write per row). The sparse cases (one-variable, three-variable,
// low-degree, lowest-degree, sparse-by-sparse) are chosen automatically from (mask, lo, deg) of the inputs.
void mul(TM &o, const TM &a, const TM &b);                  // tmjet4.jmul
void sqr(TM &o, const TM &a);                               // same bound as mul(a, a); symmetric (half the pairs)

// Functions (tmjet4.jrecip, jsqrt, jatan).
void recip(Ctx &ctx, TM &o, const TM &a);
void sqrt(Ctx &ctx, TM &o, const TM &a);
void atan(Ctx &ctx, TM &o, const TM &a);

// Bounds. lo[l] <= f <= hi[l] on the box for every function the model represents.
void bound(const TM &a, double lo[L], double hi[L]);        // uses t_k^2, t_k^4, t_k^2 t_l^2 in [0, 1]
void bound_ref(const TM &a, double lo[L], double hi[L]);    // tmjet4.bound (t_k^2 in [0, 1] only)
inline double centre(const TM &a, int l) { return a.C[0][l]; }

// Rigorous atan enclosure of a float (port of ivjet.atan_bounds). Returns false (and NaN bounds) if the
// range reduction fails (NaN input); the caller must treat that as a failure.
bool atan_bounds(double t, double &lo, double &hi);

// Constants of ivjet.
extern const double PI_LO, PI_HI, SQ2_LO, SQ2_HI;
inline double dn(double x);
inline double up(double x);

// Count of multiply-add pairs executed by mul/sqr in this thread (for benchmarks).
uint64_t pair_count();

// Testing only: true switches mul/sqr (in all threads) to the plain per-target kernel; results must be bitwise equal.
void set_simple_kernel(bool on);

}  // namespace tm4

#include <cmath>
namespace tm4 {
inline double dn(double x) { return std::nextafter(x, -INFINITY); }
inline double up(double x) { return std::nextafter(x, INFINITY); }
}  // namespace tm4
