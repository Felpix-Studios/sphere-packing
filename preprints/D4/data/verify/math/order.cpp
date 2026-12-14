// Keep the product's only use after the test. A compiler that assumes
// exceptions are unobservable can otherwise delay the multiply until then.
#include <cfenv>

double checked_square(double x) {
    if (std::feclearexcept(FE_ALL_EXCEPT)) return 0;
    double y = x * x;
    if (std::fetestexcept(FE_OVERFLOW | FE_INVALID)) return 0;
    return y;
}
