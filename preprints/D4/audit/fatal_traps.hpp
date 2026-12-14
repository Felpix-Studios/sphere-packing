// Independent control for the strict cell replay on Apple Silicon.
// The three fatal exceptions must interrupt the offending instruction.
#pragma once
#include <cfenv>
#include <csignal>
#include <sys/ucontext.h>
#include <unistd.h>

#if !defined(__APPLE__) || !defined(__arm64__)
#error "This check uses the Darwin arm64 floating-point environment."
#endif

namespace fatal_traps {
constexpr unsigned mask = __fpcr_trap_invalid | __fpcr_trap_divbyzero | __fpcr_trap_overflow;
static_assert(mask == 0x700);

// Only installed for the three deliberate errors. Check the actual exception
// syndrome, so an unrelated signal cannot satisfy a negative control.
inline void report(int signal, siginfo_t *, void *context) {
    auto *uc = static_cast<ucontext_t *>(context);
    if (signal == SIGILL && uc && uc->uc_mcontext && uc->uc_mcontext->__ns.__fpcr == mask) {
        switch (uc->uc_mcontext->__es.__esr) {
            case 0xb2800001u: _exit(81);  // invalid operation
            case 0xb2800002u: _exit(82);  // division by zero
            case 0xb2800004u: _exit(84);  // overflow
        }
    }
    _exit(89);
}

// Check the entire control register. In particular it must still select
// nearest rounding, gradual underflow, and no trap for inexact results.
[[gnu::always_inline]] inline void check() {
    fenv_t env{};
    if (std::fegetenv(&env) != 0 || env.__fpcr != mask) _exit(71);
}

[[gnu::always_inline]] inline void enable(bool testing) {
    if (testing) {
        struct sigaction action{};
        action.sa_flags = SA_SIGINFO;
        action.sa_sigaction = report;
        if (sigemptyset(&action.sa_mask) != 0 || sigaction(SIGILL, &action, nullptr) != 0)
            _exit(72);
    }
    fenv_t env{};
    if (std::fegetenv(&env) != 0) _exit(73);
    env.__fpcr |= mask;
    if (std::fesetenv(&env) != 0) _exit(74);
    check();
}
}  // namespace fatal_traps
