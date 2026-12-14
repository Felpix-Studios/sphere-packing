// Extended entry points of porter A's Arb value, for tests and diagnostics.
// mode 1 is the port (fast formula with atan, centred polynomials, holomorphy checks); the public functions use it.
// mode 2 is the Python formula (asin) with holomorphy checks: an independent second integrand for tests.
// mode 0 is the Python integrand as is: it ignores FLINT's holomorphy flag. Diagnostics only, never for a claim.
// cut_hits (may be NULL): modes 1, 2: integrand calls with the analytic flag set that were refused because the ball
// met a branch point or cut. Mode 0: calls with the flag set whose ball met a cut of sqrt or asin and that still
// returned a finite value, i.e. the calls where the Python integrand broke FLINT's contract in a way that matters.
#pragma once
#include <flint/arb.h>

#ifdef __cplusplus
extern "C" {
#endif

int l4_plackett_phi4_ex(arb_t out, arb_srcptr R, slong tol_bits, slong prec, int mode, slong* cut_hits);
int l4_point_arb_ex(arb_t out, const double c[6], int p, slong prec, slong tol_bits, int mode, slong* cut_hits);

// Diagnostic: integrand calls of this thread with order 0 and order 1 since the last reset.
void l4_arb_eval_counters(slong* n0, slong* n1, int reset);

#ifdef __cplusplus
}
#endif
