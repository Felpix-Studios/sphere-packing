// The fixed leaf interfaces of the Level 5 slow-path ports (category interface of 2026-12-02), as the cover uses
// them. The real headers are included when they exist, so a signature that drifts from these declarations fails to
// compile. The stub library (stubs.cpp) defines the same functions so that they close nothing.
#pragma once
#include "../tm2/enc.hpp"

#if __has_include("../thin/thin5.hpp")
#include "../thin/thin5.hpp"
#endif
#if __has_include("../flat/flat5.hpp")
#include "../flat/flat5.hpp"
#endif
#if __has_include("../grad/grad5.hpp")
#include "../grad/grad5.hpp"
#endif

namespace l5n {
// thin (libthin5.a)
double r2_lower(const double lo[10]);
bool th_closed(const double lo[10], const double hi[10], double *gmin);
// flat (libflat5.a)
Enc flat_phi(const double lo[10], const double hi[10]);
// grad (libgrad5.a)
Enc fu(const double lo[10], const double hi[10]);
int grad_block(const double lo[10], const double hi[10], double newhi[10]);
// grad, first-order variant of agent grad-fast (stage 2, item 2; used only under OPT_GRAD_FAST). Same return codes
// and newhi rules as fu and grad_block. When libgrad5.a lacks them, stubs.cpp defines them (closing nothing) and
// l5n_gfast_available() returns 0, so OPT_GRAD_FAST is refused.
Enc fu_fast(const double lo[10], const double hi[10]);
int grad_block_fast(const double lo[10], const double hi[10], double newhi[10]);
// grad_block with run options (grad5.hpp: GF_FIRST_ORDER = 1, GF_EARLY_UW = 2); used with 2 under OPT_GRAD_EARLY
int grad_block_opt(const double lo[10], const double hi[10], double newhi[10], unsigned opts);
}  // namespace l5n

extern "C" int l5n_stub_mask();
extern "C" int l5n_gfast_available();   // 1 if fu_fast and grad_block_fast come from the grad library (stubs.cpp)
extern "C" unsigned l5n_opts_known();   // every opts bit this build accepts (cover.cpp)     // bit 1 thin, 2 flat, 4 grad: stubbed (defined in stubs.cpp)
