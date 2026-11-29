// Arb balls with python-flint 0.9.0 semantics (src/flint/types/arb.pyx):
//   a + b, a - b, a * b, a / b  -> arb_add/sub/mul/div(res, a, b, prec), operands in source
//                                  order also for `int op arb` (python-flint's reflected methods
//                                  call arb_op(res, int, arb));
//   a ** b                      -> arb_pow(res, a, b, prec) (an int exponent becomes an exact ball);
//   -a                          -> arb_neg_round(res, a, prec);  abs(a) -> arb_abs, arb_set_round;
//   arb(int)                    -> arb_set_fmpz (exact);  arb(float) -> arf_set_d, radius 0;
//   arb(fmpq)                   -> arb_set_fmpq(prec);    float(a) -> arf_get_d(mid, ARF_RND_NEAR);
//   comparisons                 -> arb_lt, arb_le, arb_gt, arb_ge, arb_eq, arb_ne;
//   a.union(b)                  -> arb_union(prec);  a.upper()/lower() -> arb_get_ubound/lbound_arf(prec);
//   str(a)                      -> arb_get_str(a, ctx.dps, 0).
// `prec` is the process-wide ctx.prec, as in python-flint.
#pragma once
#include <flint/arb.h>
#include <flint/arf.h>
#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <cmath>
#include <string>

#include "rational.hpp"

namespace py {

struct Ctx {
    slong prec = 53;
    // python-flint utils/conversion.pxd
    static slong dps_to_prec(long n) { long v = std::lround(std::nearbyint((double)(n + 1) * 3.3219280948873626)); return v < 1 ? 1 : v; }
    static slong prec_to_dps(long n) { long v = (long)std::nearbyint((double)n / 3.3219280948873626) - 1; return v < 1 ? 1 : v; }
    void set_dps(long d) { prec = dps_to_prec(d); }
    long dps() const { return prec_to_dps(prec); }
};
extern Ctx ctx;

class Arb {
public:
    arb_t v;
    Arb() { arb_init(v); }
    Arb(const Arb& o) { arb_init(v); arb_set(v, o.v); }
    Arb(Arb&& o) noexcept { arb_init(v); arb_swap(v, o.v); }
    Arb& operator=(const Arb& o) { if (this != &o) arb_set(v, o.v); return *this; }
    Arb& operator=(Arb&& o) noexcept { arb_swap(v, o.v); return *this; }
    ~Arb() { arb_clear(v); }

    // arb(int)
    explicit Arb(long n) { arb_init(v); arb_set_si(v, n); }
    explicit Arb(int n) { arb_init(v); arb_set_si(v, n); }
    static Arb from_fmpz(const fmpz_t n) { Arb r; arb_set_fmpz(r.v, n); return r; }
    // arb(float): exact midpoint, zero radius
    static Arb from_double(double x) { Arb r; arf_set_d(arb_midref(r.v), x); mag_zero(arb_radref(r.v)); return r; }
    // arb(fmpq(...)): rounded at prec
    static Arb from_fmpq(const Q& q) { Arb r; arb_set_fmpq(r.v, q.v, ctx.prec); return r; }
    // frac_to_arb(f) in the checkers: arb(f.numerator) / arb(f.denominator)
    static Arb frac(const Q& q) {
        Arb n = from_fmpz(fmpq_numref(q.v)), d = from_fmpz(fmpq_denref(q.v)), r;
        arb_div(r.v, n.v, d.v, ctx.prec);
        return r;
    }
    static Arb pi() { Arb r; arb_const_pi(r.v, ctx.prec); return r; }

    double to_double() const { return arf_get_d(arb_midref(v), ARF_RND_NEAR); }  // float(x)
    Arb mid() const { Arb r; arf_set(arb_midref(r.v), arb_midref(v)); return r; }
    Arb rad() const { Arb r; arf_set_mag(arb_midref(r.v), arb_radref(v)); return r; }
    Arb upper() const { Arb r; arb_get_ubound_arf(arb_midref(r.v), v, ctx.prec); return r; }
    Arb lower() const { Arb r; arb_get_lbound_arf(arb_midref(r.v), v, ctx.prec); return r; }
    bool is_finite() const { return arb_is_finite(v); }
    bool is_exact() const { return arb_is_exact(v); }
    Arb sqrt() const { Arb r; arb_sqrt(r.v, v, ctx.prec); return r; }
    Arb acos() const { Arb r; arb_acos(r.v, v, ctx.prec); return r; }
    Arb asin() const { Arb r; arb_asin(r.v, v, ctx.prec); return r; }
    Arb cos() const { Arb r; arb_cos(r.v, v, ctx.prec); return r; }
    Arb sin() const { Arb r; arb_sin(r.v, v, ctx.prec); return r; }
    Arb exp() const { Arb r; arb_exp(r.v, v, ctx.prec); return r; }
    Arb log() const { Arb r; arb_log(r.v, v, ctx.prec); return r; }
    Arb atan() const { Arb r; arb_atan(r.v, v, ctx.prec); return r; }
    static Arb atan2(const Arb& y, const Arb& x) { Arb r; arb_atan2(r.v, y.v, x.v, ctx.prec); return r; }
    Arb union_(const Arb& o) const { Arb r; arb_union(r.v, v, o.v, ctx.prec); return r; }
    Arb union_(double o) const { return union_(from_double(o)); }
    std::string str() const {
        char* c = arb_get_str(v, ctx.dps(), 0);
        std::string s(c);
        flint_free(c);
        return s;
    }

    Arb operator-() const { Arb r; arb_neg_round(r.v, v, ctx.prec); return r; }
    friend Arb abs(const Arb& a) { Arb r; arb_abs(r.v, a.v); arb_set_round(r.v, r.v, ctx.prec); return r; }
};

// Conversions of Python scalars on the other side of an operator.
inline Arb A(long n) { return Arb(n); }
inline Arb A(int n) { return Arb((long)n); }
inline Arb A(double x) { return Arb::from_double(x); }
inline const Arb& A(const Arb& a) { return a; }

#define PY_ARB_BINOP(OP, FN)                                                                         \
    inline Arb operator OP(const Arb& a, const Arb& b) { Arb r; FN(r.v, a.v, b.v, ctx.prec); return r; } \
    inline Arb operator OP(const Arb& a, long b) { return a OP A(b); }                              \
    inline Arb operator OP(const Arb& a, int b) { return a OP A((long)b); }                         \
    inline Arb operator OP(const Arb& a, double b) { return a OP A(b); }                            \
    inline Arb operator OP(long a, const Arb& b) { return A(a) OP b; }                              \
    inline Arb operator OP(int a, const Arb& b) { return A((long)a) OP b; }                         \
    inline Arb operator OP(double a, const Arb& b) { return A(a) OP b; }
PY_ARB_BINOP(+, arb_add)
PY_ARB_BINOP(-, arb_sub)
PY_ARB_BINOP(*, arb_mul)
PY_ARB_BINOP(/, arb_div)
#undef PY_ARB_BINOP

inline Arb& operator+=(Arb& a, const Arb& b) { a = a + b; return a; }
inline Arb& operator-=(Arb& a, const Arb& b) { a = a - b; return a; }
inline Arb& operator*=(Arb& a, const Arb& b) { a = a * b; return a; }
inline Arb& operator/=(Arb& a, const Arb& b) { a = a / b; return a; }
inline Arb& operator*=(Arb& a, long b) { a = a * b; return a; }
inline Arb& operator/=(Arb& a, long b) { a = a / b; return a; }

inline Arb pow(const Arb& a, const Arb& b) { Arb r; arb_pow(r.v, a.v, b.v, ctx.prec); return r; }
inline Arb pow(const Arb& a, long b) { return pow(a, A(b)); }
inline Arb pow(long a, const Arb& b) { return pow(A(a), b); }

#define PY_ARB_CMP(OP, FN)                                                       \
    inline bool operator OP(const Arb& a, const Arb& b) { return FN(a.v, b.v); } \
    inline bool operator OP(const Arb& a, long b) { return a OP A(b); }          \
    inline bool operator OP(const Arb& a, int b) { return a OP A((long)b); }     \
    inline bool operator OP(const Arb& a, double b) { return a OP A(b); }        \
    inline bool operator OP(long a, const Arb& b) { return A(a) OP b; }          \
    inline bool operator OP(int a, const Arb& b) { return A((long)a) OP b; }     \
    inline bool operator OP(double a, const Arb& b) { return A(a) OP b; }
PY_ARB_CMP(<, arb_lt)
PY_ARB_CMP(<=, arb_le)
PY_ARB_CMP(>, arb_gt)
PY_ARB_CMP(>=, arb_ge)
PY_ARB_CMP(==, arb_eq)
PY_ARB_CMP(!=, arb_ne)
#undef PY_ARB_CMP

}  // namespace py
