// Build-time platform checks. The checkers need IEEE binary64 arithmetic in the C++ double type:
// no x87 extended precision, no fast-math. A target that fails these checks does not compile.
#pragma once
#include <cfloat>
#include <climits>
#include <limits>

static_assert(CHAR_BIT == 8, "8-bit bytes required");
static_assert(sizeof(double) == 8 && std::numeric_limits<double>::is_iec559, "IEEE 754 binary64 double required");
static_assert(FLT_EVAL_METHOD == 0, "double arithmetic must be evaluated in binary64 (use x86-64 SSE2 or AArch64, not x87)");
#if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
#error "build without -ffast-math"
#endif
