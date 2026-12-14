#pragma once
#include <cstdlib>
#include <cstring>

// Negative controls only. Do a real operation just after the worker clears
// its flags. The normal rejection test must still see it after all the work.
inline void exception_control(const char *name) {
    volatile double zero = 0.0, large = 0x1p+1023;
    volatile double result;
    if (std::strcmp(name, "invalid") == 0) result = zero / zero;
    else if (std::strcmp(name, "divzero") == 0) result = 1.0 / zero;
    else if (std::strcmp(name, "overflow") == 0) result = large * large;
    else std::abort();
    (void)result;
}
