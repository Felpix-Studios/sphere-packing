// Stub leaf libraries: compiled with L5N_STUBS = the mask of the leaf libraries that are missing at build time
// (bit 1 thin, 2 flat, 4 grad; the Makefile sets it). A stub closes nothing: fu and flat_phi return bad = true,
// th_closed returns false, grad_block returns 0 with newhi = hi. The stub r2_lower returns -inf, so TH is never
// tried. Native mode refuses to run with any stub unless OPT_ALLOW_STUBS is set (tests only).
#include "leaves.hpp"
#include <cmath>

#ifndef L5N_STUBS
#error "L5N_STUBS must be defined (see Makefile)"
#endif

#ifndef L5N_GFAST
#error "L5N_GFAST must be defined (see Makefile): 1 if libgrad5.a defines fu_fast and grad_block_fast"
#endif

extern "C" int l5n_stub_mask() { return L5N_STUBS; }
extern "C" int l5n_gfast_available() { return (L5N_GFAST && !(L5N_STUBS & 4)) ? 1 : 0; }

namespace l5n {
#if L5N_STUBS & 1
double r2_lower(const double *) { return -INFINITY; }
bool th_closed(const double *, const double *, double *gmin) {
    if (gmin) *gmin = -INFINITY;
    return false;
}
#endif
#if L5N_STUBS & 2
Enc flat_phi(const double *, const double *) { return Enc{NAN, NAN, true}; }
#endif
#if L5N_STUBS & 4
Enc fu(const double *, const double *) { return Enc{NAN, NAN, true}; }
int grad_block(const double *, const double *hi, double newhi[10]) {
    for (int k = 0; k < 10; k++) newhi[k] = hi[k];
    return 0;
}
#endif
#if (L5N_STUBS & 4) || !L5N_GFAST
// no first-order grad variant in this build: OPT_GRAD_FAST is refused (l5n_opts_known), and these close nothing
Enc fu_fast(const double *, const double *) { return Enc{NAN, NAN, true}; }
int grad_block_fast(const double *, const double *hi, double newhi[10]) {
    for (int k = 0; k < 10; k++) newhi[k] = hi[k];
    return 0;
}
int grad_block_opt(const double *, const double *hi, double newhi[10], unsigned) {
    for (int k = 0; k < 10; k++) newhi[k] = hi[k];
    return 0;
}
#endif
}  // namespace l5n
