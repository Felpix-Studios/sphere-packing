#include "pynum.hpp"

#include <limits>

#if defined(__x86_64__) || defined(_M_X64)
#include <xmmintrin.h>
#endif

namespace d4 {

double acos(double x) {
    double r = std::acos(x);
    if (std::isnan(r) && !std::isnan(x)) throw py::ValueError("math domain error");
    return r;
}

double tan(double x) {
    double r = std::tan(x);
    if (std::isnan(r) && !std::isnan(x)) throw py::ValueError("math domain error");
    return r;
}

double atan2(double y, double x) { return std::atan2(y, x); }

double atan(double x) { return std::atan(x); }

double py_sum(const std::vector<double>& items) {
    if (items.empty()) return 0.0;
    double f_result = 0.0, c = 0.0;
    for (double x : items) {
        double t = f_result + x;
        if (std::fabs(f_result) >= std::fabs(x)) c += (f_result - t) + x;
        else c += (x - t) + f_result;
        f_result = t;
    }
    if (c != 0.0 && std::isfinite(c)) f_result += c;
    return f_result;
}

// numpy 2.x _function_base_impl.linspace, endpoint=True, scalar start and stop.
std::vector<double> linspace(double start, double stop, long num) {
    if (num < 0) throw py::ValueError("Number of samples, " + std::to_string(num) + ", must be non-negative.");
    std::vector<double> y((size_t)num);
    long div = num - 1;
    double delta = stop - start;
    for (long i = 0; i < num; i++) y[(size_t)i] = (double)i;
    if (div > 0) {
        double step = delta / (double)div;
        if (step == 0.0) {
            for (double& v : y) { v = v / (double)div; v = v * delta; }
        } else {
            for (double& v : y) v = v * step;
        }
    } else {
        for (double& v : y) v = v * delta;
    }
    for (double& v : y) v = v + start;
    if (num > 1) y.back() = stop;
    return y;
}

void FpTrap::check(const char* op) const {
    int flags = std::fetestexcept(FE_OVERFLOW | FE_INVALID);
    if (flags & FE_OVERFLOW) throw py::FloatingPointError(std::string("overflow encountered in ") + op);
    if (flags & FE_INVALID) throw py::FloatingPointError(std::string("invalid value encountered in ") + op);
}

namespace {

// The control register that governs binary64 arithmetic. Fail closed: on a platform without a register check below, the
// check throws, because nothing there tells whether the rounding mode and gradual underflow are in force.
//  - x86-64: SSE2 does the double arithmetic, so MXCSR counts. glibc's fegetround() reads only the x87 control word and
//    would miss a changed MXCSR. Rounding control is bits 13 and 14, flush-to-zero bit 15, denormals-are-zero bit 6.
//  - AArch64 (Linux and macOS): FPCR. RMode is bits 22 and 23, FZ bit 24, AH bit 1 (alternate handling), FIZ bit 0
//    (flush of denormal inputs).
void require_control_register() {
#if defined(__x86_64__) || defined(_M_X64)
    const unsigned csr = _mm_getcsr();
    if (csr & 0x6000u) throw py::RuntimeError("floating-point rounding mode (MXCSR) is not round-to-nearest");
    if (csr & 0x8000u) throw py::RuntimeError("floating-point environment flushes subnormal results (MXCSR FTZ)");
    if (csr & 0x0040u) throw py::RuntimeError("floating-point environment treats subnormal inputs as zero (MXCSR DAZ)");
#elif defined(__aarch64__)
    unsigned long long fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fpcr & (3ull << 22)) throw py::RuntimeError("floating-point rounding mode (FPCR) is not round-to-nearest");
    if (fpcr & (1ull << 24)) throw py::RuntimeError("floating-point environment flushes subnormal results (FPCR FZ)");
    if (fpcr & 3ull) throw py::RuntimeError("floating-point environment uses alternate handling or flushes subnormal inputs (FPCR AH or FIZ)");
#else
    throw py::RuntimeError("unsupported platform: no floating-point control register check for this architecture");
#endif
}

}  // namespace

void require_ieee_environment() {
    require_control_register();
    if (std::fegetround() != FE_TONEAREST) throw py::RuntimeError("floating-point rounding mode is not round-to-nearest");
    // The arithmetic itself, through volatile operands so that the compiler cannot fold it. Round-to-nearest-even gives 1.0 for
    // 1 + 2^-60 and for the tie 1 + 2^-53, and 1 + 2^-51 for the tie 1 + 3 * 2^-53. Upward, downward and toward-zero rounding
    // give other results on at least one of the four lines.
    volatile double one = 1.0, tiny = 0x1p-60, tie = 0x1p-53, tie3 = 0x3p-53;
    volatile double up = one + tiny, down = -one - tiny, even = one + tie, odd = one + tie3;
    if (up != 1.0 || down != -1.0 || even != 1.0 || odd != 1.0 + 0x1p-51)
        throw py::RuntimeError("floating-point arithmetic is not round-to-nearest-even");
    volatile double denorm = std::numeric_limits<double>::denorm_min();
    volatile double half = 0.5;
    double product = denorm * 2.0;           // 2^-1073, exact only with gradual underflow
    double halved = denorm * half;           // ties to even: 0
    if (product != 2.0 * std::numeric_limits<double>::denorm_min() || product == 0.0 || halved != 0.0)
        throw py::RuntimeError("floating-point environment flushes subnormals");
}

}  // namespace d4
