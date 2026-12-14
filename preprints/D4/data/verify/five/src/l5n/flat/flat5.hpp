// Level 5 flat-layer derivative Phi (port of c5_flat.evaluate and c5_flat.enclose). See NOTES.md.
#pragma once
#include "../tm2/enc.hpp"

namespace l5n {

// c5_flat.enclose on one box. lo, hi: the ten squared edges in EDGES5 order.
// Returns the 'Phi' pair and the BAD flag. Leaf test F01 of py_leaves: !bad && isfinite(lo) && hi < 0.
// bad is also set (fail closed) when the exponent from LAM_P is not 2 or 3, when an input is not finite,
// when lo[k] > hi[k], or when hi[0] > 8 (the polynomial branch of lam_01 needs D_01 <= 8).
Enc flat_phi(const double lo[10], const double hi[10]);

// Same computation, with the intermediate bounds (for tests).
struct FlatDetail {
    double mlo, mhi;      // bound of 'main'
    double dlo, dhi;      // bound of 'dlam'
    double Plo, Phi;      // bound of P (eps^0 part)
    double philo, phihi;  // the 'Phi' pair
    bool bad;
};
FlatDetail flat_detail(const double lo[10], const double hi[10]);

// The exponent in use (2 or 3), read once from LAM_P like lamp.py (default 2); 0 if LAM_P is invalid.
int flat_lam_p();

}  // namespace l5n
