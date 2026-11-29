// Exact rationals with Python fractions.Fraction semantics, on FLINT fmpq.
// Mixed comparisons with binary64 are exact (as Fraction does); conversion to binary64
// is correctly rounded half to even (Python int/int true division), with OverflowError.
#pragma once
#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <cstdint>
#include <string>

namespace py {

class Q {
public:
    fmpq_t v;

    Q() { fmpq_init(v); }
    Q(long n) { fmpq_init(v); fmpq_set_si(v, n, 1); }                 // Fraction(int)
    Q(int n) : Q((long)n) {}
    Q(long n, long d);                                               // Fraction(n, d)
    Q(const Q& o) { fmpq_init(v); fmpq_set(v, o.v); }
    Q(Q&& o) noexcept { fmpq_init(v); fmpq_swap(v, o.v); }
    Q& operator=(const Q& o) { if (this != &o) fmpq_set(v, o.v); return *this; }
    Q& operator=(Q&& o) noexcept { fmpq_swap(v, o.v); return *this; }
    ~Q() { fmpq_clear(v); }

    static Q parse(const std::string& text);         // Fraction(str), Python 3.14 grammar
    static Q from_integer_string(const std::string& decimal);  // Fraction(int(decimal))
    static Q from_fmpz(const fmpz_t n) { Q r; fmpz_set(fmpq_numref(r.v), n); fmpz_one(fmpq_denref(r.v)); return r; }
    static Q from_double(double x);                  // Fraction(float), exact; ValueError/OverflowError for nan/inf
    static const Q& one();

    double to_double() const;                        // float(Fraction)
    std::string str() const;                         // str(Fraction)
    bool is_zero() const { return fmpq_is_zero(v); }
    int sign() const { return fmpq_sgn(v); }
    bool is_integer() const { return fmpz_is_one(fmpq_denref(v)); }

    Q operator-() const { Q r; fmpq_neg(r.v, v); return r; }
    Q pow(long e) const;                             // Fraction ** int

    friend Q operator+(const Q& a, const Q& b) { Q r; fmpq_add(r.v, a.v, b.v); return r; }
    friend Q operator-(const Q& a, const Q& b) { Q r; fmpq_sub(r.v, a.v, b.v); return r; }
    friend Q operator*(const Q& a, const Q& b) { Q r; fmpq_mul(r.v, a.v, b.v); return r; }
    friend Q operator/(const Q& a, const Q& b);
    Q& operator+=(const Q& b) { fmpq_add(v, v, b.v); return *this; }
    Q& operator-=(const Q& b) { fmpq_sub(v, v, b.v); return *this; }
    Q& operator*=(const Q& b) { fmpq_mul(v, v, b.v); return *this; }

    friend int cmp(const Q& a, const Q& b) { return fmpq_cmp(a.v, b.v); }
    friend bool operator==(const Q& a, const Q& b) { return fmpq_equal(a.v, b.v); }
    friend bool operator!=(const Q& a, const Q& b) { return !fmpq_equal(a.v, b.v); }
    friend bool operator<(const Q& a, const Q& b) { return fmpq_cmp(a.v, b.v) < 0; }
    friend bool operator<=(const Q& a, const Q& b) { return fmpq_cmp(a.v, b.v) <= 0; }
    friend bool operator>(const Q& a, const Q& b) { return fmpq_cmp(a.v, b.v) > 0; }
    friend bool operator>=(const Q& a, const Q& b) { return fmpq_cmp(a.v, b.v) >= 0; }
};

// Fraction compared with a Python float: exact for finite floats; for inf and nan Python
// compares 0.0 with the float instead.
bool lt(const Q& a, double b);
bool le(const Q& a, double b);
bool gt(const Q& a, double b);
bool ge(const Q& a, double b);
bool eq(const Q& a, double b);

// Correctly rounded fmpz/fmpz to binary64 (CPython long_true_divide).
double fmpz_ratio_to_double(const fmpz_t num, const fmpz_t den);

}  // namespace py
