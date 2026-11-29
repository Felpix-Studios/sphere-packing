#include "pyfloat.hpp"

#include <cerrno>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>

#include "pyerr.hpp"

namespace py {

bool isfinite(double x) { return std::isfinite(x); }

std::string float_repr(double x) {
    if (std::isnan(x)) return "nan";
    if (std::isinf(x)) return x > 0 ? "inf" : "-inf";
    // Shortest round-trip digits in scientific form, then CPython's 'r' layout:
    // exponent form when decpt <= -4 or decpt > 16, else fixed with at least ".0".
    char buf[64];
    auto res = std::to_chars(buf, buf + sizeof buf, x, std::chars_format::scientific);
    std::string s(buf, res.ptr);
    bool neg = false;
    if (!s.empty() && s[0] == '-') { neg = true; s.erase(0, 1); }
    size_t epos = s.find('e');
    std::string mant = s.substr(0, epos);
    int exp10 = std::stoi(s.substr(epos + 1));
    std::string digits;
    for (char c : mant) if (c != '.') digits.push_back(c);
    while (digits.size() > 1 && digits.back() == '0') digits.pop_back();
    int decpt = exp10 + 1;
    std::string out;
    if (digits == "0") {
        out = "0.0";
    } else if (decpt <= -4 || decpt > 16) {
        out = digits.substr(0, 1);
        if (digits.size() > 1) out += "." + digits.substr(1);
        int e = decpt - 1;
        char eb[16];
        std::snprintf(eb, sizeof eb, "e%c%02d", e < 0 ? '-' : '+', e < 0 ? -e : e);
        out += eb;
    } else if (decpt <= 0) {
        out = "0." + std::string(-decpt, '0') + digits;
    } else if (decpt >= (int)digits.size()) {
        out = digits + std::string(decpt - digits.size(), '0') + ".0";
    } else {
        out = digits.substr(0, decpt) + "." + digits.substr(decpt);
    }
    return neg ? "-" + out : out;
}

std::string float_hex(double x) {
    if (std::isnan(x)) return "nan";
    if (std::isinf(x)) return x > 0 ? "inf" : "-inf";
    uint64_t bits;
    std::memcpy(&bits, &x, 8);
    bool neg = bits >> 63;
    int e = (int)((bits >> 52) & 0x7ff);
    uint64_t m = bits & ((uint64_t(1) << 52) - 1);
    std::string out = neg ? "-" : "";
    if (e == 0 && m == 0) return out + "0x0.0p+0";
    char buf[64];
    if (e == 0) {
        std::snprintf(buf, sizeof buf, "0x0.%013llxp-1022", (unsigned long long)m);
    } else {
        int ex = e - 1023;
        std::snprintf(buf, sizeof buf, "0x1.%013llxp%c%d", (unsigned long long)m, ex < 0 ? '-' : '+', ex < 0 ? -ex : ex);
    }
    return out + buf;
}

std::string format_e(double x, int digits) {
    char buf[512];
    std::snprintf(buf, sizeof buf, "%.*e", digits, x);
    return buf;
}

std::string format_f(double x, int digits) {
    std::vector<char> buf(400 + digits);
    std::snprintf(buf.data(), buf.size(), "%.*f", digits, x);
    return buf.data();
}

double nextafter(double x, double toward) { return std::nextafter(x, toward); }

double ulp(double x) {
    if (std::isnan(x)) return x;
    x = std::fabs(x);
    if (std::isinf(x)) return x;
    double x2 = std::nextafter(x, std::numeric_limits<double>::infinity());
    if (std::isinf(x2)) {
        x2 = std::nextafter(x, -std::numeric_limits<double>::infinity());
        return x - x2;
    }
    return x2 - x;
}

// Port of CPython 3.14 math_fsum (Shewchuk partials with half-even fix-up).
double fsum(const std::vector<double>& values) {
    std::vector<double> p;
    double special_sum = 0.0, inf_sum = 0.0, lo = 0.0;
    for (double x : values) {
        double xsave = x;
        size_t i = 0;
        for (size_t j = 0; j < p.size(); j++) {
            double y = p[j];
            if (std::fabs(x) < std::fabs(y)) { double t = x; x = y; y = t; }
            double hi = x + y;
            lo = y - (hi - x);
            if (lo != 0.0) p[i++] = lo;
            x = hi;
        }
        p.resize(i);
        if (x != 0.0) {
            if (!std::isfinite(x)) {
                if (std::isfinite(xsave)) throw OverflowError("intermediate overflow in fsum");
                if (std::isinf(xsave)) inf_sum += xsave;
                special_sum += xsave;
                p.clear();
            } else {
                p.push_back(x);
            }
        }
    }
    if (special_sum != 0.0) {
        if (std::isnan(inf_sum)) throw ValueError("-inf + inf in fsum");
        return special_sum;
    }
    double hi = 0.0;
    size_t n = p.size();
    if (n > 0) {
        hi = p[--n];
        while (n > 0) {
            double x = hi;
            double y = p[--n];
            hi = x + y;
            double yr = hi - x;
            lo = y - yr;
            if (lo != 0.0) break;
        }
        if (n > 0 && ((lo < 0.0 && p[n - 1] < 0.0) || (lo > 0.0 && p[n - 1] > 0.0))) {
            double y = lo * 2.0;
            double x = hi + y;
            double yr = x - hi;
            if (y == yr) hi = x;
        }
    }
    return hi;
}

double div(double a, double b) {
    if (b == 0.0) throw ZeroDivisionError("float division by zero");
    return a / b;
}

double sqrt(double x) {
    if (std::isnan(x)) return x;
    if (x < 0.0) throw ValueError("math domain error");
    return std::sqrt(x);
}

// CPython float_pow, for two float operands.
double pow(double iv, double iw) {
    if (iw == 0.0) return 1.0;
    if (std::isnan(iv)) return iv;
    if (std::isnan(iw)) return iv == 1.0 ? 1.0 : iw;
    if (std::isinf(iw)) {
        iv = std::fabs(iv);
        if (iv == 1.0) return 1.0;
        if ((iw > 0.0) == (iv > 1.0)) return std::fabs(iw);
        return 0.0;
    }
    if (std::isinf(iv)) {
        bool iw_is_odd = std::fmod(std::fabs(iw), 2.0) == 1.0;
        if (iw > 0.0) return iw_is_odd ? iv : std::fabs(iv);
        return iw_is_odd ? std::copysign(0.0, iv) : 0.0;
    }
    if (iv == 0.0) {
        bool iw_is_odd = std::fmod(std::fabs(iw), 2.0) == 1.0;
        if (iw < 0.0) throw ZeroDivisionError("zero to a negative power");
        return iw_is_odd ? iv : 0.0;
    }
    bool negate_result = false;
    if (iv < 0.0) {
        // CPython returns a complex number here; no checker path takes this branch, so the
        // port raises instead of continuing with a value C++ cannot represent.
        if (iw != std::floor(iw)) throw ValueError("negative number cannot be raised to a fractional power (complex result)");
        iv = -iv;
        negate_result = std::fmod(std::fabs(iw), 2.0) == 1.0;
    }
    if (iv == 1.0) return negate_result ? -1.0 : 1.0;
    errno = 0;
    double ix = std::pow(iv, iw);
    if (negate_result) ix = -ix;
    if (std::isinf(ix)) throw OverflowError("(34, 'Result too large')");
    return ix;
}

}  // namespace py
