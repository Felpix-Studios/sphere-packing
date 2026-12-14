// Level 5 thin-layer leaf test (TH): port of c5_thin.r2_lower and c5_thin.closed, with c4_thin.lower in seven
// box variables (the six squared edges of a facet and R^2 in [r2_lower, 2]). One box per call.
// Boxes: lo[10], hi[10], the ten squared edges in the order of c5_value.EDGES5 (01 02 03 04 12 13 14 23 24 34).
// Exponent p = 3 (Level 5 runs with LAM_P=3); th_closed_p takes p in {2, 3} explicitly.
#pragma once

namespace l5n {

// Lower bound for the squared circumradius of every legal simplex in the box.
// Use squared edge endpoints in [4, 8] on the replay grid and the arithmetic
// environment of §10.1. The constant candidate rounds 8/5 down (§§9.6, 10.8).
double r2_lower(const double lo[10]);

// c5_thin.closed for one box with LAM_P=3: requires 4 <= lo <= hi <= 8 and every facet to pass
// c4_thin.lower (ok and Glo > 0) with R^2 in [r2_lower(lo), 2]. *gmin (may be nullptr) gets the minimum of the
// facet Glo values where true and -inf where false. Stops at the first failing facet (same decision).
// Fail closed: NaN anywhere, a thrown error, or a wrong floating-point environment gives false.
bool th_closed(const double lo[10], const double hi[10], double *gmin);

// Same with the exponent p (2 or 3; any other value gives false).
bool th_closed_p(const double lo[10], const double hi[10], double *gmin, int p);

// c4_thin.lower in 7 variables for one facet: D6lo/D6hi the six squared edges of T in the order of c4_thin.TE
// (01 02 03 12 13 23), R^2 in [r2lo, r2hi]. Returns ok; *Glo valid where ok (else -inf or a value to ignore).
bool thin_lower7(const double D6lo[6], const double D6hi[6], double r2lo, double r2hi, int p, double *Glo);

}  // namespace l5n
