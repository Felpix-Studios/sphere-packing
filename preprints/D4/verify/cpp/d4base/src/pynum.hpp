// D4-local numeric helpers that mirror what the Python checkers take from `math` and NumPy.
//   Python builtins min/max on floats (first argument wins ties and NaN), math.acos, math.tan,
//   math.atan2 with CPython's error behaviour, np.linspace, np.errstate(over/invalid='raise')
//   and the checkers' IEEE-environment assumptions.
#pragma once
#include <cfenv>
#include <cmath>
#include <string>
#include <vector>

#include "pyerr.hpp"

namespace d4 {

constexpr double PI = 3.141592653589793;   // math.pi

// Python max(a, b) / min(a, b) for two floats: returns a unless b is strictly greater/less.
inline double pymax(double a, double b) { return b > a ? b : a; }
inline double pymin(double a, double b) { return b < a ? b : a; }

double acos(double x);          // math.acos: ValueError("math domain error") for |x| > 1
double tan(double x);           // math.tan: ValueError for infinities
double atan2(double y, double x);
double atan(double x);

// sum(iterable of floats) with start 0: CPython 3.12+ adds float items with Neumaier compensated
// summation (the result is f_result + c at the end when c is finite).
double py_sum(const std::vector<double>& items);

// np.linspace(start, stop, num) with endpoint=True, float64.
std::vector<double> linspace(double start, double stop, long num);

// np.errstate(over='raise', invalid='raise'): clear the flags, run numpy-equivalent operations,
// then call check("add") and so on. Raises FloatingPointError("overflow encountered in add")
// or ("invalid value encountered in add") like NumPy; overflow is reported first.
class FpTrap {
public:
    FpTrap() { std::feclearexcept(FE_ALL_EXCEPT); }
    void check(const char* op) const;
    void clear() const { std::feclearexcept(FE_ALL_EXCEPT); }
};

// Fail closed unless the process runs with round-to-nearest and gradual underflow, which the
// Bernstein rounding arguments assume. Throws py::RuntimeError.
void require_ieee_environment();

}  // namespace d4
