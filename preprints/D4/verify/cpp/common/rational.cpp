#include "rational.hpp"

#include <flint/flint.h>

#include <cmath>
#include <cstring>

#include "pyerr.hpp"

namespace py {

Q::Q(long n, long d) {
    fmpq_init(v);
    if (d == 0) throw ZeroDivisionError("Fraction(" + std::to_string(n) + ", 0)");
    fmpq_set_si(v, n, 1);
    fmpz_t dd;
    fmpz_init_set_si(dd, d);
    fmpq_div_fmpz(v, v, dd);
    fmpz_clear(dd);
}

const Q& Q::one() {
    static Q o(1);
    return o;
}

namespace {

// Python's \s for an ASCII str: space, \t \n \v \f \r and \x1c-\x1f.
bool is_space(unsigned char c) {
    return c == ' ' || (c >= 9 && c <= 13) || (c >= 0x1c && c <= 0x1f);
}
bool is_digit(unsigned char c) { return c >= '0' && c <= '9'; }

// Matches `\d+(_\d+)*` greedily at s[i]; returns the end index or npos. Digits only, no
// underscore at either end, no doubled underscore.
size_t digits_with_underscores(const std::string& s, size_t i) {
    if (i >= s.size() || !is_digit(s[i])) return std::string::npos;
    size_t j = i;
    while (j < s.size() && is_digit(s[j])) j++;
    while (j + 1 < s.size() && s[j] == '_' && is_digit(s[j + 1])) {
        j++;
        while (j < s.size() && is_digit(s[j])) j++;
    }
    return j;
}

std::string strip_underscores(const std::string& s) {
    std::string out;
    for (char c : s) if (c != '_') out.push_back(c);
    return out;
}

void set_fmpz_decimal(fmpz_t z, const std::string& digits) {
    if (digits.empty()) { fmpz_zero(z); return; }
    if (fmpz_set_str(z, digits.c_str(), 10) != 0) throw ValueError("bad integer literal");
}

}  // namespace

// Python 3.14 fractions._RATIONAL_FORMAT, ASCII input.
Q Q::parse(const std::string& s) {
    auto fail = [&]() -> Q { throw ValueError("Invalid literal for Fraction: '" + s + "'"); };
    for (unsigned char c : s) if (c >= 0x80) return fail();
    size_t i = 0, n = s.size();
    while (i < n && is_space(s[i])) i++;
    bool neg = false;
    if (i < n && (s[i] == '+' || s[i] == '-')) { neg = s[i] == '-'; i++; }
    // lookahead (?=\d|\.\d)
    if (!(i < n && (is_digit(s[i]) || (s[i] == '.' && i + 1 < n && is_digit(s[i + 1]))))) return fail();
    size_t num_end = digits_with_underscores(s, i);
    std::string num = num_end == std::string::npos ? std::string() : s.substr(i, num_end - i);
    size_t j = num_end == std::string::npos ? i : num_end;
    std::string denom, decimal, exponent;
    bool have_denom = false, have_decimal = false, have_exp = false;
    // Alternative 1: \s*/\s*denom
    size_t k = j;
    while (k < n && is_space(s[k])) k++;
    if (k < n && s[k] == '/') {
        k++;
        while (k < n && is_space(s[k])) k++;
        size_t e = digits_with_underscores(s, k);
        if (e == std::string::npos) return fail();
        denom = s.substr(k, e - k);
        have_denom = true;
        j = e;
    } else {
        // Alternative 2: (\.decimal)? (E exp)?
        if (j < n && s[j] == '.') {
            have_decimal = true;
            size_t e = digits_with_underscores(s, j + 1);
            if (e == std::string::npos) { decimal.clear(); j = j + 1; }
            else { decimal = s.substr(j + 1, e - j - 1); j = e; }
        }
        if (j < n && (s[j] == 'e' || s[j] == 'E')) {
            size_t m = j + 1;
            if (m < n && (s[m] == '+' || s[m] == '-')) m++;
            size_t e = digits_with_underscores(s, m);
            if (e != std::string::npos) {
                exponent = s.substr(j + 1, e - j - 1);
                have_exp = true;
                j = e;
            }
        }
    }
    while (j < n && is_space(s[j])) j++;
    if (j != n) return fail();
    (void)have_decimal;
    fmpz_t numerator, denominator, t;
    fmpz_init(numerator); fmpz_init(denominator); fmpz_init(t);
    set_fmpz_decimal(numerator, strip_underscores(num));
    if (have_denom) {
        set_fmpz_decimal(denominator, strip_underscores(denom));
        if (fmpz_is_zero(denominator)) {
            fmpz_clear(numerator); fmpz_clear(denominator); fmpz_clear(t);
            throw ZeroDivisionError("Fraction(" + strip_underscores(num.empty() ? "0" : num) + ", 0)");
        }
    } else {
        fmpz_one(denominator);
        std::string dec = strip_underscores(decimal);
        if (!dec.empty()) {
            fmpz_ui_pow_ui(t, 10, dec.size());
            fmpz_mul(numerator, numerator, t);
            fmpz_t d; fmpz_init(d);
            set_fmpz_decimal(d, dec);
            fmpz_add(numerator, numerator, d);
            fmpz_clear(d);
            fmpz_mul(denominator, denominator, t);
        }
        if (have_exp) {
            std::string ex = strip_underscores(exponent);
            long e = std::stol(ex);
            if (e >= 0) { fmpz_ui_pow_ui(t, 10, (ulong)e); fmpz_mul(numerator, numerator, t); }
            else { fmpz_ui_pow_ui(t, 10, (ulong)(-e)); fmpz_mul(denominator, denominator, t); }
        }
    }
    if (neg) fmpz_neg(numerator, numerator);
    Q r;
    fmpq_set_fmpz_frac(r.v, numerator, denominator);
    fmpz_clear(numerator); fmpz_clear(denominator); fmpz_clear(t);
    return r;
}

Q Q::from_integer_string(const std::string& decimal) {
    Q r;
    if (fmpz_set_str(fmpq_numref(r.v), decimal.c_str(), 10) != 0) throw ValueError("bad integer: " + decimal);
    fmpz_one(fmpq_denref(r.v));
    return r;
}

Q Q::from_double(double x) {
    if (std::isnan(x)) throw ValueError("cannot convert NaN to integer ratio");
    if (std::isinf(x)) throw OverflowError("cannot convert Infinity to integer ratio");
    Q r;
    if (x == 0.0) return r;
    int e;
    double m = std::frexp(x, &e);  // x = m * 2^e, 0.5 <= |m| < 1
    double mi = std::ldexp(m, 53);  // exact integer
    e -= 53;
    fmpz_t num;
    fmpz_init(num);
    fmpz_set_d(num, mi);
    fmpz_t den;
    fmpz_init(den);
    fmpz_one(den);
    if (e >= 0) fmpz_mul_2exp(num, num, e);
    else fmpz_mul_2exp(den, den, -e);
    fmpq_set_fmpz_frac(r.v, num, den);
    fmpz_clear(num);
    fmpz_clear(den);
    return r;
}

// CPython long_true_divide: correctly rounded, half to even, gradual underflow,
// OverflowError("integer division result too large for a float").
double fmpz_ratio_to_double(const fmpz_t num_in, const fmpz_t den_in) {
    if (fmpz_is_zero(den_in)) throw ZeroDivisionError("division by zero");
    if (fmpz_is_zero(num_in)) {
        return (fmpz_sgn(den_in) < 0) ? -0.0 : 0.0;
    }
    bool neg = (fmpz_sgn(num_in) < 0) != (fmpz_sgn(den_in) < 0);
    fmpz_t a, b, q, r, t;
    fmpz_init(a); fmpz_init(b); fmpz_init(q); fmpz_init(r); fmpz_init(t);
    fmpz_abs(a, num_in);
    fmpz_abs(b, den_in);
    slong la = fmpz_bits(a), lb = fmpz_bits(b);
    // E = floor(log2(a/b)) exactly.
    slong E = la - lb;
    if (E >= 0) { fmpz_mul_2exp(t, b, E); if (fmpz_cmp(a, t) < 0) E--; }
    else { fmpz_mul_2exp(t, a, -E); if (fmpz_cmp(t, b) < 0) E--; }
    double result;
    if (E >= 1024) {
        fmpz_clear(a); fmpz_clear(b); fmpz_clear(q); fmpz_clear(r); fmpz_clear(t);
        throw OverflowError("integer division result too large for a float");
    }
    slong ex = (E > -1022 ? E : -1022) - 52;  // exponent of the unit in the last place
    if (ex >= 0) { fmpz_mul_2exp(t, b, ex); fmpz_fdiv_qr(q, r, a, t); }
    else { fmpz_mul_2exp(t, a, -ex); fmpz_set(b, b); fmpz_fdiv_qr(q, r, t, b); fmpz_set(t, b); }
    // Round half to even: compare 2r with the divisor t.
    fmpz_mul_2exp(r, r, 1);
    int c = fmpz_cmp(r, t);
    if (c > 0 || (c == 0 && fmpz_is_odd(q))) fmpz_add_ui(q, q, 1);
    // q < 2^54, exactly representable.
    double qd = fmpz_get_d(q);
    result = std::ldexp(qd, (int)ex);
    fmpz_clear(a); fmpz_clear(b); fmpz_clear(q); fmpz_clear(r); fmpz_clear(t);
    if (std::isinf(result)) throw OverflowError("integer division result too large for a float");
    return neg ? -result : result;
}

double Q::to_double() const { return fmpz_ratio_to_double(fmpq_numref(v), fmpq_denref(v)); }

std::string Q::str() const {
    char* c = fmpq_get_str(nullptr, 10, v);
    std::string s(c);
    flint_free(c);
    return s;
}

Q operator/(const Q& a, const Q& b) {
    if (fmpq_is_zero(b.v)) {
        throw ZeroDivisionError("Fraction(" + a.str() + ", 0)");
    }
    Q r;
    fmpq_div(r.v, a.v, b.v);
    return r;
}

Q Q::pow(long e) const {
    if (e < 0 && fmpq_is_zero(v)) throw ZeroDivisionError("Fraction(1, 0)");
    Q r;
    fmpq_pow_si(r.v, v, e);
    return r;
}

namespace {
int cmp_q_d(const Q& a, double b) {
    Q bq = Q::from_double(b);
    return fmpq_cmp(a.v, bq.v);
}
}  // namespace

bool lt(const Q& a, double b) { if (!std::isfinite(b)) return 0.0 < b; return cmp_q_d(a, b) < 0; }
bool le(const Q& a, double b) { if (!std::isfinite(b)) return 0.0 <= b; return cmp_q_d(a, b) <= 0; }
bool gt(const Q& a, double b) { if (!std::isfinite(b)) return 0.0 > b; return cmp_q_d(a, b) > 0; }
bool ge(const Q& a, double b) { if (!std::isfinite(b)) return 0.0 >= b; return cmp_q_d(a, b) >= 0; }
bool eq(const Q& a, double b) { if (!std::isfinite(b)) return false; return cmp_q_d(a, b) == 0; }

}  // namespace py
