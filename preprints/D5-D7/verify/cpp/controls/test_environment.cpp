// Negative controls for the run-time binary64 checks. Switches the live FPU to each directed rounding
// mode, to flush-to-zero and (x86-64 only) to denormals-are-zero, and requires the checkers to reject a
// Bernstein split and their array environment check. Then restores round-to-nearest and requires acceptance.
//
//   test_environment
//
// The rounding mode is set through libc (fesetround). Flush-to-zero and denormals-are-zero are control
// register bits that libc does not expose portably, so they are set directly:
//   AArch64 (macOS, Linux): FPCR bit 24 (FZ), read and written with mrs and msr.
//   x86-64 (Linux, macOS):  MXCSR bit 15 (FTZ) and bit 6 (DAZ), read and written with _mm_getcsr and _mm_setcsr.
// On any other CPU the program prints that it cannot set the control bits and exits 1, so the check
// fails closed instead of passing without having tested anything.
//
// The D5 probes are the functions of D5/d5.cpp. The D6 probes are the functions of the D6 checker
// and are present when the D6 checker is linked in (build.sh defines HAVE_D6 then). The program
// prints the rows it ran and fails closed if any row differs from the expected verdict.
#include <fenv.h>

#if defined(__x86_64__)
#include <xmmintrin.h>
#endif

#include <functional>

#include "../D5/d5.hpp"
#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#ifdef HAVE_D6
#include "../D6/d6.hpp"
#endif

using js::Value;
using py::require;

// ---- the control register of this CPU: read, write, and the bits that switch on non-IEEE modes
#if defined(__aarch64__)
#define HAVE_FP_CONTROL 1
static unsigned long long read_fp_control() {
    unsigned long long v;
    __asm__ __volatile__("mrs %0, fpcr" : "=r"(v));
    return v;
}
static void write_fp_control(unsigned long long v) { __asm__ __volatile__("msr fpcr, %0" : : "r"(v)); }
static const unsigned long long kFlushToZero = 1ULL << 24;  // FPCR.FZ
static const unsigned long long kDenormalsAreZero = 0;      // not used: FZ also flushes denormal inputs on AArch64
static const unsigned long long kStickyFlags = 0;           // FPCR holds no exception flags
#elif defined(__x86_64__)
#define HAVE_FP_CONTROL 1
static unsigned long long read_fp_control() { return _mm_getcsr(); }
static void write_fp_control(unsigned long long v) { _mm_setcsr((unsigned int)v); }
static const unsigned long long kFlushToZero = 1ULL << 15;      // MXCSR.FTZ
static const unsigned long long kDenormalsAreZero = 1ULL << 6;  // MXCSR.DAZ
static const unsigned long long kStickyFlags = 0x3F;            // MXCSR bits 0-5 are exception flags that arithmetic sets
#endif

#ifdef HAVE_FP_CONTROL
static const int kModes[3] = {FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO};

// outcome(fn): 'rejected' on ValueError or ArithmeticError, 'accepted' on a normal return.
static std::string outcome(const std::function<void()>& fn) {
    try {
        fn();
        return "accepted";
    } catch (const py::ValueError&) {
        return "rejected";
    } catch (const py::ArithmeticError&) {
        return "rejected";
    }
}

static Value probe() {
    py::T3 B(4, 4, 25);  // np.zeros((4, 4, 25))
    Value row = Value::object();
#ifdef HAVE_D6
    row.set("D6_split", Value::str(outcome([&] { d6::split_bernstein_axis_f64(B, 0.0, 2); })));
    row.set("D6_env", Value::str(outcome([] { d6::check_binary64_environment(); })));
    row.set("D6_arrays", Value::str(outcome([] { d6::check_runtime_binary64_arrays(); })));
#endif
    row.set("D5_split", Value::str(outcome([&] { d5::split_bernstein_axis_f64(B, 0.0, 2); })));
    row.set("D5_arrays", Value::str(outcome([] { d5::check_runtime_binary64_arrays(); })));
    return row;
}

int main() {
    return cli::run_main([&]() -> int {
        Value res = Value::object();
        const char* names[3] = {"upward", "downward", "toward_zero"};
        for (int i = 0; i < 3; i++) {
            require(::fesetround(kModes[i]) == 0 && ::fegetround() == kModes[i]);
            res.set(names[i], probe());
            ::fesetround(FE_TONEAREST);
        }
        require(::fegetround() == FE_TONEAREST);
        // Control bits. The register is saved first and written back after each probe. The probe inputs
        // are volatile loads, so the compiler cannot fold the arithmetic that the mode changes.
        const unsigned long long saved = read_fp_control();
        write_fp_control(saved | kFlushToZero);
        require((read_fp_control() & kFlushToZero) != 0, "could not set flush-to-zero");
        res.set("flush_to_zero", probe());
        write_fp_control(saved);
        if (kDenormalsAreZero != 0) {
            write_fp_control(saved | kDenormalsAreZero);
            require((read_fp_control() & kDenormalsAreZero) != 0, "could not set denormals-are-zero");
            res.set("denormals_are_zero", probe());
            write_fp_control(saved);
        }
        require(((read_fp_control() ^ saved) & ~kStickyFlags) == 0 && ::fegetround() == FE_TONEAREST, "could not restore the floating-point control register");
        res.set("nearest_restored", probe());
        js::DumpOptions o;
        o.indent = 1;
        std::cout << js::dump(res, o) << std::endl;
        bool ok = true;
        for (size_t i = 0; i < res.keys.size(); i++) {
            const char* want = res.keys[i] == "nearest_restored" ? "accepted" : "rejected";
            for (const auto& v : res.vals[i].vals) ok = ok && v.s == want;
        }
        if (!ok) throw cli::SystemExit("ENVIRONMENT CONTROLS: FAIL");
        std::cout << "ENVIRONMENT CONTROLS: PASS" << std::endl;
        return 0;
    });
}
#else
int main() {
    return cli::run_main([&]() -> int {
        throw cli::SystemExit("test_environment cannot set the floating-point control bits on this CPU (supported: AArch64, x86-64); "
                              "the environment controls did not run");
    });
}
#endif
