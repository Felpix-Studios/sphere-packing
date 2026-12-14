// Copy of cpp/l4/cover/fp.hpp in namespace l5n, plus fp_env_ok() (copy of cpp/l5/cover/cover.cpp). Formulas unchanged.
// Outward rounding helpers and rigorous atan bounds. Port of ivjet.py (dn, up, i_mul, atan_bounds).
// The guarded build requires strict exception semantics, separate binary64
// operations and nearest rounding. The pragma controls contraction only.
#pragma once
#if defined(__FAST_MATH__)
#error "compile without -ffast-math / -Ofast: the error model needs IEEE 754 round-to-nearest arithmetic"
#endif
#pragma clang fp contract(off)
#include <cmath>
#include <cstdint>
#include <cstring>
#include <limits>
#include <stdexcept>
#include "atan_table2.hpp"

namespace l5n {

inline constexpr double PINF = std::numeric_limits<double>::infinity();
inline constexpr double NINF = -std::numeric_limits<double>::infinity();

inline uint64_t bits_of(double x) { uint64_t u; std::memcpy(&u, &x, 8); return u; }
inline double of_bits(uint64_t u) { double x; std::memcpy(&x, &u, 8); return x; }

// up(x) == std::nextafter(x, +inf) and dn(x) == std::nextafter(x, -inf) for every double, including
// +-0, subnormals, +-inf and NaN (checked against std::nextafter in test_fp).
inline double up(double x) {
    uint64_t u = bits_of(x);
    if (__builtin_expect((u & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL || x == 0.0, 0)) {
        if (x != x || x == PINF) return x;
        if (x == NINF) return -std::numeric_limits<double>::max();
        return std::numeric_limits<double>::denorm_min();       // x = +0 or -0
    }
    return of_bits((int64_t)u < 0 ? u - 1 : u + 1);
}
inline double dn(double x) {
    uint64_t u = bits_of(x);
    if (__builtin_expect((u & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL || x == 0.0, 0)) {
        if (x != x || x == NINF) return x;
        if (x == PINF) return std::numeric_limits<double>::max();
        return -std::numeric_limits<double>::denorm_min();
    }
    return of_bits((int64_t)u < 0 ? u + 1 : u - 1);
}

// numpy.maximum / numpy.minimum: NaN in either argument gives NaN.
inline double nmax(double a, double b) { if (a != a || b != b) return std::numeric_limits<double>::quiet_NaN(); return a > b ? a : b; }
inline double nmin(double a, double b) { if (a != a || b != b) return std::numeric_limits<double>::quiet_NaN(); return a < b ? a : b; }
inline bool isfin(double x) { return std::isfinite(x); }

inline constexpr double PI_LO = 3.141592653589793;              // float(pi) < pi
inline constexpr double PI_HI = 0x1.921fb54442d19p+1;                          // pi < next float
inline constexpr double SQ2_LO = 0x1.6a09e667f3bccp+0;
inline constexpr double SQ2_HI = 0x1.6a09e667f3bcep+0;

inline void i_mul(double alo, double ahi, double blo, double bhi, double& lo, double& hi) {
    double p1 = alo * blo, p2 = alo * bhi, p3 = ahi * blo, p4 = ahi * bhi;
    lo = dn(nmin(nmin(p1, p2), nmin(p3, p4)));
    hi = up(nmax(nmax(p1, p2), nmax(p3, p4)));
}
// Same result as i_mul, faster when 0 <= alo <= ahi and 0 <= blo <= bhi: rounding to nearest is monotone, so
// fl(alo*blo) is the smallest and fl(ahi*bhi) the largest of the four rounded products.
inline void i_mul_nn(double alo, double ahi, double blo, double bhi, double& lo, double& hi) {
    if (alo >= 0 && blo >= 0 && ahi >= alo && bhi >= blo) { lo = dn(alo * blo); hi = up(ahi * bhi); }
    else i_mul(alo, ahi, blo, bhi, lo, hi);
}

// Rigorous lo <= atan(t) <= hi. Port of ivjet.atan_bounds (kept as the reference; atan_bounds below is faster). Python asserts uhi < 0.0986 after the three
// half-angle steps; that fails only for t = NaN. The port throws there (fail closed: the run stops).
inline void atan_bounds_ref(double t, double& flo_out, double& fhi_out) {
    double a = std::fabs(t);
    bool big = a > 1.0;
    double safe = big ? a : 1.0;
    double ulo = big ? dn(1.0 / safe) : a;
    double uhi = big ? up(1.0 / safe) : a;
    for (int it = 0; it < 3; ++it) {
        double slo = dn(std::sqrt(dn(1.0 + dn(ulo * ulo))));
        double shi = up(std::sqrt(up(1.0 + up(uhi * uhi))));
        double dlo = dn(1.0 + slo), dhi = up(1.0 + shi);
        ulo = nmax(dn(ulo / dhi), 0.0);
        uhi = up(uhi / dlo);
    }
    if (!(uhi < 0.0986)) throw std::runtime_error("atan_bounds: argument not a number");
    double u2lo = nmax(dn(ulo * ulo), 0.0), u2hi = up(uhi * uhi);
    double slo = dn(1.0 / 19.0), shi = up(1.0 / 19.0);
    for (int k = 17; k > 0; k -= 2) {
        double plo, phi;
        i_mul_nn(u2lo, u2hi, slo, shi, plo, phi);
        double nslo = dn(dn(1.0 / k) - phi);
        double nshi = up(up(1.0 / k) - plo);
        slo = nslo; shi = nshi;
    }
    double rlo, rhi;
    i_mul_nn(ulo, uhi, slo, shi, rlo, rhi);
    rlo = dn(8.0 * dn(rlo - 1e-22));
    rhi = up(8.0 * up(rhi + 1e-22));
    rlo = nmax(rlo, 0.0);
    double flo = big ? dn(PI_LO / 2 - rhi) : rlo;
    double fhi = big ? up(PI_HI / 2 - rlo) : rhi;
    if (t < 0) { flo_out = -fhi; fhi_out = -flo; }
    else { flo_out = flo; fhi_out = fhi; }
}


// Table reduction (preprint, Section 10.5). For 0 <= x <= 1 use
// k = floor(fl(64*x + 1/2)), c = k/64 and atan(x) = atan(c) + atan((x-c)/(1+x*c)).
// Both the index addition and x-c may round. The directed quotient endpoints
// v use the rounded numerator and satisfy |v| < 1/127. The one-sided error
// allowance 3u|v| (u = 2^-53) includes numerator rounding, polynomial evaluation
// and the alternating tail. It also covers a correction that underflows to zero.
// We widen by fl(2^-50 |v|) and step outwards even if that allowance rounds to
// zero. Finally add the tabulated interval for atan(c) with outward rounding.
inline double atan_p(double v) {
    const double w = v * v;
    const double q = (1.0 / 3.0) - w * ((1.0 / 5.0) - w * (1.0 / 7.0));
    return v - (v * w) * q;
}
inline double atan_core_lo(double x) {     // lower bound of atan(x), 0 <= x <= 1
    const int k = (int)(x * 64.0 + 0.5);
    const double c = k * (1.0 / 64.0);
    const double num = x - c;
    const double dlo = dn(1.0 + dn(x * c)), dhi = up(1.0 + up(x * c));
    const double v = num >= 0 ? dn(num / dhi) : dn(num / dlo);
    const double p = atan_p(v);
    const double E = std::ldexp(std::fabs(v), -50);
    return dn(ATAN_LO[k] + dn(p - E));
}
inline double atan_core_hi(double x) {     // upper bound of atan(x), 0 <= x <= 1
    const int k = (int)(x * 64.0 + 0.5);
    const double c = k * (1.0 / 64.0);
    const double num = x - c;
    const double dlo = dn(1.0 + dn(x * c)), dhi = up(1.0 + up(x * c));
    const double v = num >= 0 ? up(num / dlo) : up(num / dhi);
    const double p = atan_p(v);
    const double E = std::ldexp(std::fabs(v), -50);
    return up(ATAN_HI[k] + up(p + E));
}
inline void atan_bounds(double t, double& lo, double& hi) {
    if (t != t) throw std::runtime_error("atan_bounds: argument not a number");
    const double a = std::fabs(t);
    double flo, fhi;
    if (a <= 1.0) {
        flo = atan_core_lo(a);
        fhi = atan_core_hi(a);
        flo = nmax(flo, 0.0);
    } else {
        const double ulo = nmax(dn(1.0 / a), 0.0), uhi = nmin(up(1.0 / a), 1.0);
        flo = dn(PI_LO / 2 - atan_core_hi(uhi));
        fhi = up(PI_HI / 2 - nmax(atan_core_lo(ulo), 0.0));
    }
    if (t < 0) { lo = -fhi; hi = -flo; }
    else { lo = flo; hi = fhi; }
}

// Run-time check of the floating-point environment (copy of fp_env_ok in cpp/l5/cover/cover.cpp): round to
// nearest even and gradual underflow. Every entry point must call it and refuse to accept anything if it fails.
inline bool fp_env_ok() {
    volatile double one = 1.0, half_ulp = 0x1p-53, above = 0x1.0000000000001p-53;
    volatile double a = one + half_ulp;                 // tie: rounds to even, 1.0
    volatile double b = one + above;                    // just above the tie: rounds up to 1 + 2^-52
    volatile double c = -one - half_ulp;                // tie, negative side: -1.0
    volatile double d = -one - above;                   // -(1 + 2^-52)
    if (!(a == 1.0 && b == 1.0 + 0x1p-52 && c == -1.0 && d == -(1.0 + 0x1p-52))) return false;
    volatile double tiny = 0x1p-1022, two = 2.0;
    volatile double e = tiny / two;                     // subnormal, must not flush to 0
    volatile double eta = 0x1p-1074;
    volatile double f = eta + eta;                      // subnormal sum, must not read as 0
    return e == 0x1p-1023 && e > 0.0 && f == 0x1p-1073;
}

}  // namespace l5n
