// Arb centre value for the four-site cover. See the preprint, Section 10.9.
//
// The callbacks for one integral share a mutable workspace. Keep FLINT at one
// thread throughout evaluation. The checker runs independent worker processes
// in parallel and rejects a nonserial FLINT setting before quadrature.
#pragma once
#include <flint/arb.h>

#ifdef __cplusplus
extern "C" {
#endif

enum {
    L4A_OK = 0,          // finite ball returned
    L4A_NOT_DOMAIN = 1,  // det Gram(H) <= 0, or Cm singular, or R not a usable correlation matrix
    L4A_NONFINITE = 2,   // a ball came out non-finite (NaN or infinite radius)
    L4A_BAD_INPUT = 3,   // non-finite input, p not in {2, 3}, bad precision, asymmetric R
    L4A_NOT_SERIAL = 4   // FLINT thread count differs from one
};

// Defaults of c4_cell.point: working precision 64 bits, integral tolerance 2^-40.
#define L4A_PREC 64
#define L4A_TOL_BITS 40

// Arb enclosure of g = gamma_4/2 at the point c (six squared edge lengths of T in the order 01,02,03,12,13,23;
// doubles taken as exact rationals), edge weight exponent p in {2, 3}. On failure out is set to indeterminate.
int l4_point_arb(arb_t out, const double c[6], int p, slong prec, slong tol_bits);

// lo <= g(c) <= hi, outward rounded to double (prec 64, tol 2^-40). On failure lo = -inf, hi = +inf.
int l4_point_bounds(const double c[6], int p, double* lo, double* hi);

// The V test of bb4_cover.run: returns 1 iff the Arb ball g(c) - slack is strictly positive (Python `dv > 0`,
// with v = c4_cell.point(c) and dv = v - arb(slack)). Returns 0 in every other case: any failure, slack not finite.
// vlo (may be NULL): a lower bound of g(c) - slack rounded down to double (-inf on failure).
// status (may be NULL): the L4A_* code of the point evaluation (L4A_BAD_INPUT if slack is not finite).
int l4_v_test(const double c[6], int p, double slack, double* vlo, int* status);

// Phi_4(R) = (solid angle)/(2 pi^2) for a 4x4 correlation matrix R given as 16 arb entries, row-major.
// R must be symmetric (entries identical balls, else L4A_BAD_INPUT) and certainly positive definite in ball
// arithmetic (else L4A_NOT_DOMAIN); only off-diagonal entries are read (unit diagonal). Python default tol_bits 120.
int l4_plackett_phi4(arb_t out, arb_srcptr R, slong tol_bits, slong prec);

// Optional: free FLINT's thread-local caches at the end of a worker thread.
void l4_arb_thread_cleanup(void);

#ifdef __cplusplus
}
#endif
