// Python float (binary64) semantics used by the checkers: repr, hex, printf-style
// formats, math.nextafter, math.ulp, math.fsum, and Python's raising float division,
// square root and power. Every function matches CPython 3.14 on IEEE binary64.
#pragma once
#include <string>
#include <vector>

namespace py {

std::string float_repr(double x);              // repr(x), also used by json.dumps
std::string float_hex(double x);               // x.hex()
std::string format_e(double x, int digits);    // f'{x:.{digits}e}'
std::string format_f(double x, int digits);    // f'{x:.{digits}f}'
double nextafter(double x, double toward);     // math.nextafter(x, toward)
double ulp(double x);                          // math.ulp(x)
double fsum(const std::vector<double>& values);  // math.fsum, with its OverflowError and ValueError
bool isfinite(double x);

// Python float operators that raise where C returns inf or nan.
double div(double a, double b);                // a / b: ZeroDivisionError("float division by zero")
double sqrt(double x);                         // math.sqrt: ValueError("math domain error") for x < 0
double pow(double x, double y);                // x ** y for two floats (CPython float_pow rules)

}  // namespace py
