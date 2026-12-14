#include <cmath>
extern thread_local unsigned scale_warning;
// Degree-2 Taylor models in NV box variables (NV = 6, 7, 10), one box per object. Port of tmjet.py.
// Built from cpp/l4/cover/tm.hpp with the number of variables as a template parameter.
//
// A TM<NV> represents f on a box by f(c + r t) in c0 + c1.t + t^T c2 t + [-rem, rem], t in [-1, 1]^NV, with
// c2 indexed by the NC = NV (NV + 1) / 2 monomials t_k t_l, k <= l, in numpy.triu_indices(NV) order:
// (0,0), (0,1), ..., (0,NV-1), (1,1), (1,2), ...
//
// Remainder charges (preprint, Sections 10.2 to 10.4). RND pays for
// coefficient rounding. INFL covers relative losses in computing the charges.
// The scale guards bound amplification of absolute losses before the next
// update adds TINY = 2^-250. A failed guard invalidates the computation.
// A failed domain test or a nonfinite endpoint cannot certify a bound.
//
// Differences from tmjet.py marked below:
// D1. Use x*x*x for cubes in the remainder charges.
// D2. Reject nonfinite centres in jrecip and jsqrt.
// D3. The nonthrowing jatan flags a NaN centre and returns a NaN remainder.
// D4. Invalid indices, intervals and exponents give a NaN remainder.
#pragma once
#include <cstdlib>
#include <limits>
#include "fp2.hpp"

namespace l5n {

inline constexpr double RND = 1e-15;
inline constexpr double INFL = 1.0 + 1e-10;
inline constexpr double TINY = 0x1p-250;
inline constexpr double QNAN = std::numeric_limits<double>::quiet_NaN();

// The proof uses two multiplications for cubes. The pow branch is for tests only.
inline double cube(double x) {
#ifdef L5N_TM2_NUMPY_POW
    return std::pow(x, 3.0);
#else
    return x * x * x;
#endif
}

template <int NV_>
struct Tri {
    static constexpr int NC = NV_ * (NV_ + 1) / 2;
    int iu[NC], ju[NC];
    bool diag[NC];
    constexpr Tri() : iu{}, ju{}, diag{} {
        int k = 0;
        for (int i = 0; i < NV_; ++i)
            for (int j = i; j < NV_; ++j) { iu[k] = i; ju[k] = j; diag[k] = (i == j); ++k; }
    }
};

template <int NV_>
struct TM {
    static_assert(NV_ >= 1 && NV_ <= 16, "TM: number of variables");
    static constexpr int NV = NV_;
    static constexpr int NC = NV_ * (NV_ + 1) / 2;
    double c0;
    double c1[NV_];
    double c2[NC];
    double rem;
    // Cached 1-norms of c1 and c2 (sequential sums, numpy order). Every function that builds a TM calls fin()
    // after the last change to c1 or c2; a caller that writes c1 or c2 directly must call fin() itself.
    double n1c, n2c;
    double n1() const { return n1c; }
    double n2() const { return n2c; }
    double cnorm() const { return (std::fabs(c0) + n1c) + n2c; }
    void fin() {
        double s = 0.0;
        for (int k = 0; k < NV_; ++k) s += std::fabs(c1[k]);
        n1c = s;
        s = 0.0;
        for (int k = 0; k < NC; ++k) s += std::fabs(c2[k]);
        n2c = s;
    }
};

using TM6 = TM<6>;
using TM7 = TM<7>;
using TM10 = TM<10>;

template <int NV>
inline TM<NV> tm_zero() {
    TM<NV> r;
    r.c0 = 0;
    for (int k = 0; k < NV; ++k) r.c1[k] = 0;
    for (int k = 0; k < TM<NV>::NC; ++k) r.c2[k] = 0;
    r.rem = 0; r.n1c = 0; r.n2c = 0;
    return r;
}

// tmjet.var: variable k on [lo, hi]
template <int NV>
inline TM<NV> var(int k, double lo, double hi) {
    TM<NV> r = tm_zero<NV>();
    double c = 0.5 * (lo + hi);
    c = nmin(nmax(c, lo), hi);
    r.c0 = c;
    // D4: invalid variable index, empty or non-finite interval: rem = NaN (tmjet returns a finite model there)
    if (k < 0 || k >= NV || !(lo <= hi) || !std::isfinite(lo) || !std::isfinite(hi)) { r.rem = QNAN; return r; }
    r.c1[k] = up(nmax(c - lo, hi - c));
    r.fin();
    return r;
}

// tmjet.const: a constant in [clo, chi]
template <int NV>
inline TM<NV> cst(double clo, double chi) {
    TM<NV> r = tm_zero<NV>();
    double c = 0.5 * (clo + chi);
    r.c0 = c;
    r.rem = (clo == chi) ? 0.0 : up(nmax(c - clo, chi - c));
    if (!(clo <= chi) || !std::isfinite(clo) || !std::isfinite(chi)) r.rem = QNAN;     // D4
    return r;
}
template <int NV>
inline TM<NV> cst(double c) { return cst<NV>(c, c); }

template <int NV>
inline TM<NV> jadd(const TM<NV>& a, const TM<NV>& b) {
    TM<NV> r;
    r.c0 = a.c0 + b.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c1[k] + b.c1[k];
    for (int k = 0; k < TM<NV>::NC; ++k) r.c2[k] = a.c2[k] + b.c2[k];
    r.rem = (a.rem + b.rem + RND * (a.cnorm() + b.cnorm())) * INFL + TINY;
    r.fin();
    return r;
}
template <int NV>
inline TM<NV> jsub(const TM<NV>& a, const TM<NV>& b) {
    TM<NV> r;
    r.c0 = a.c0 - b.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c1[k] - b.c1[k];
    for (int k = 0; k < TM<NV>::NC; ++k) r.c2[k] = a.c2[k] - b.c2[k];
    r.rem = (a.rem + b.rem + RND * (a.cnorm() + b.cnorm())) * INFL + TINY;
    r.fin();
    return r;
}
template <int NV>
inline TM<NV> jneg(const TM<NV>& a) {
    TM<NV> r;
    r.c0 = -a.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = -a.c1[k];
    for (int k = 0; k < TM<NV>::NC; ++k) r.c2[k] = -a.c2[k];
    r.rem = a.rem;
    r.n1c = a.n1c;          // |-x| = |x|: same sums
    r.n2c = a.n2c;
    return r;
}
// multiply by the float c
template <int NV>
inline TM<NV> jscale(const TM<NV>& a, double c) {
    TM<NV> r;
    double ac = std::fabs(c);
    if (!(ac==0 || ac>=0x1p-900)) scale_warning |= 2u;
    r.rem = (ac * a.rem + RND * ac * a.cnorm()) * INFL + TINY;
    r.c0 = a.c0 * c;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c1[k] * c;
    for (int k = 0; k < TM<NV>::NC; ++k) r.c2[k] = a.c2[k] * c;
    r.fin();
    return r;
}
// multiply by a constant known to lie in [clo, chi]
template <int NV>
inline TM<NV> jscale_iv(const TM<NV>& a, double clo, double chi) {
    double c = 0.5 * (clo + chi);
    double w = up(nmax(c - clo, chi - c));
    TM<NV> r = jscale(a, c);
    r.rem = (r.rem + w * (a.cnorm() + a.rem)) * INFL + TINY;
    return r;
}

template <int NV>
inline TM<NV> jmul(const TM<NV>& a, const TM<NV>& b) {
    double n1a = a.n1(), n2a = a.n2(), n1b = b.n1(), n2b = b.n2();
    double A0 = std::fabs(a.c0), B0 = std::fabs(b.c0);
    TM<NV> r;
    r.c0 = a.c0 * b.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c0 * b.c1[k] + b.c0 * a.c1[k];
    // c2 = a0 b2 + b0 a2 + a1[IU] b1[JU] + OFF (a1[JU] b1[IU]), OFF = 0 on the diagonal (numpy adds 0.0 * x there)
    {
        int k = 0;
        for (int i = 0; i < NV; ++i) {
            const double ai = a.c1[i], bi = b.c1[i];
            r.c2[k] = a.c0 * b.c2[k] + b.c0 * a.c2[k] + ai * bi + 0.0 * (ai * bi);
            ++k;
            for (int j = i + 1; j < NV; ++j, ++k)
                r.c2[k] = a.c0 * b.c2[k] + b.c0 * a.c2[k] + ai * b.c1[j] + 1.0 * (a.c1[j] * bi);
        }
    }
    double na = A0 + n1a + n2a, nb = B0 + n1b + n2b;
    if (!(na==0 || na>=0x1p-900 || nb<=0x1p100)) scale_warning |= 1u;
    double rem = a.rem * (nb + b.rem) + b.rem * na + n1a * n2b + n2a * n1b + n2a * n2b + RND * na * nb;
    r.rem = rem * INFL + TINY;
    r.fin();
    return r;
}

// tmjet._split: B >= sup |a - a0| on the box
template <int NV>
inline double split_bound(const TM<NV>& a) { return (a.n1() + a.n2() + a.rem) * INFL; }

template <int NV>
inline TM<NV> jrecip(const TM<NV>& a, bool& bad) {
    double n1 = a.n1(), n2 = a.n2();
    double B = (n1 + n2 + a.rem) * INFL;
    double A0 = std::fabs(a.c0);
    bool b = !(A0 > B * (1.0 + 1e-9)) || !std::isfinite(a.c0);     // D2: non-finite c0
    if (b) bad = true;
    double a0 = b ? 1.0 : a.c0;
    if (!(std::fabs(a0)>=0x1p-300 && std::fabs(a0)<=0x1p300)) scale_warning |= 4u;
    A0 = b ? 1.0 : A0;
    B = b ? 0.0 : B;
    double r0 = 1.0 / a0;
    // s = abar / a0, |s| <= tau; 1/a = (1/a0) (1 - s + s^2 - s^3/(1 + s))
    TM<NV> s;
    s.c0 = 0.0;
    for (int k = 0; k < NV; ++k) s.c1[k] = a.c1[k] * r0;
    for (int k = 0; k < TM<NV>::NC; ++k) s.c2[k] = a.c2[k] * r0;
    s.rem = (std::fabs(r0) * a.rem + 4 * RND * std::fabs(r0) * (n1 + n2)) * INFL + TINY;
    s.fin();
    double tau = B / A0 * (1.0 + 1e-12);
    TM<NV> p = jmul(s, s);
    TM<NV> q;
    q.c0 = 1.0 - s.c0 + p.c0;
    for (int k = 0; k < NV; ++k) q.c1[k] = p.c1[k] - s.c1[k];
    for (int k = 0; k < TM<NV>::NC; ++k) q.c2[k] = p.c2[k] - s.c2[k];
    q.fin();
    q.rem = (s.rem + p.rem + RND * (1.0 + s.cnorm() + p.cnorm()) + cube(tau) / (1.0 - tau)) * INFL + TINY;   // D1
    TM<NV> out = jscale(q, r0);
    out.rem = (out.rem + 4 * RND * std::fabs(r0) * (q.cnorm() + q.rem)) * INFL + TINY;   // 1/a0 is rounded
    if (b) out.rem = 0.0;
    return out;
}

template <int NV>
inline TM<NV> jsqrt(const TM<NV>& a, bool& bad) {
    double n1 = a.n1(), n2 = a.n2();
    double B = (n1 + n2 + a.rem) * INFL;
    bool b = !(a.c0 > B * (1.0 + 1e-9)) || !std::isfinite(a.c0);  // D2: non-finite c0
    if (b) bad = true;
    double a0 = b ? 1.0 : a.c0;
    if (!(std::fabs(a0)>=0x1p-300 && std::fabs(a0)<=0x1p300)) scale_warning |= 4u;
    B = b ? 0.0 : B;
    double r0 = 1.0 / a0;
    TM<NV> s;
    s.c0 = 0.0;
    for (int k = 0; k < NV; ++k) s.c1[k] = a.c1[k] * r0;
    for (int k = 0; k < TM<NV>::NC; ++k) s.c2[k] = a.c2[k] * r0;
    s.rem = (std::fabs(r0) * a.rem + 4 * RND * std::fabs(r0) * (n1 + n2)) * INFL + TINY;
    s.fin();
    double tau = B / a0 * (1.0 + 1e-12);
    TM<NV> p = jmul(s, s);
    // sqrt(1 + s) = 1 + s/2 - s^2/8 + R, |R| <= tau^3 / (16 (1 - tau)^(5/2))
    double omt = 1.0 - tau;
    double R = cube(tau) / (16.0 * (omt * omt) * std::sqrt(omt)) * (1.0 + 1e-9);      // D1
    TM<NV> q;
    q.c0 = 1.0 + 0.5 * s.c0 - 0.125 * p.c0;
    for (int k = 0; k < NV; ++k) q.c1[k] = 0.5 * s.c1[k] - 0.125 * p.c1[k];
    for (int k = 0; k < TM<NV>::NC; ++k) q.c2[k] = 0.5 * s.c2[k] - 0.125 * p.c2[k];
    q.fin();
    q.rem = (0.5 * s.rem + 0.125 * p.rem + RND * (1.0 + s.cnorm() + p.cnorm()) + R) * INFL + TINY;
    double g = std::sqrt(a0);
    TM<NV> out = jscale(q, g);
    out.rem = (out.rem + 4 * RND * g * (q.cnorm() + q.rem)) * INFL + TINY;     // sqrt(a0) is rounded
    if (b) out.rem = 0.0;
    return out;
}

// atan(a0 + abar) = atan(a0) + abar/(1 + a0^2) - a0 abar^2/(1 + a0^2)^2 + R, |R| <= B^3/3 (|atan'''| <= 2).
// FAST selects table reduction instead of three half-angle steps (Section 10.5).
template <bool FAST, int NV>
inline TM<NV> jatan_impl(const TM<NV>& a) {
    double B = split_bound(a);
    if (!(B<=0x1p80 && std::fabs(a.c0)<=0x1p80)) scale_warning |= 8u;
    double lo, hi;
    if (FAST) atan_bounds(a.c0, lo, hi); else atan_bounds_ref(a.c0, lo, hi);   // both throw on NaN
    double v = 0.5 * (lo + hi);
    double w = up(nmax(v - lo, hi - v));
    double d = 1.0 / (1.0 + a.c0 * a.c0);
    TM<NV> s = a;
    s.c0 = 0.0;
    TM<NV> p = jmul(s, s);
    double k1 = d, k2 = -a.c0 * d * d;
    double ak1 = std::fabs(k1), ak2 = std::fabs(k2);
    double rem = (ak1 * s.rem + ak2 * p.rem + 8 * RND * (ak1 * s.cnorm() + ak2 * p.cnorm())
                  + 8 * RND * (ak1 * B + ak2 * B * B) + cube(B) / 3.0 * (1.0 + 1e-9) + w     // D1
                  + RND * (std::fabs(v) + std::fabs(k2 * p.c0)));         // rounding of v + k2 * p.c0
    TM<NV> r;
    r.c0 = v + k2 * p.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = k1 * s.c1[k] + k2 * p.c1[k];
    for (int k = 0; k < TM<NV>::NC; ++k) r.c2[k] = k1 * s.c2[k] + k2 * p.c2[k];
    r.rem = rem * INFL + TINY;
    r.fin();
    return r;
}
// cpp/l4 semantics: throws std::runtime_error on NaN c0 (Python raises AssertionError there).
template <int NV>
inline TM<NV> jatan(const TM<NV>& a) { return jatan_impl<false>(a); }
template <int NV>
inline TM<NV> jatan_fast(const TM<NV>& a) { return jatan_impl<true>(a); }
// Non-throwing form (D3): NaN c0 sets bad and returns a model with rem = NaN.
template <int NV>
inline TM<NV> jatan(const TM<NV>& a, bool& bad) {
    if (a.c0 != a.c0) { bad = true; TM<NV> r = tm_zero<NV>(); r.c0 = QNAN; r.rem = QNAN; return r; }
    return jatan_impl<false>(a);
}
template <int NV>
inline TM<NV> jatan_fast(const TM<NV>& a, bool& bad) {
    if (a.c0 != a.c0) { bad = true; TM<NV> r = tm_zero<NV>(); r.c0 = QNAN; r.rem = QNAN; return r; }
    return jatan_impl<true>(a);
}

// tmjet.where for one box: m ? a : b
template <int NV>
inline TM<NV> where(bool m, const TM<NV>& a, const TM<NV>& b) { return m ? a : b; }
template <int NV>
inline double centre(const TM<NV>& a) { return a.c0; }

// tmjet.bound: (lo, hi) enclosing the range on the box; uses t_k^2 in [0, 1]. Sequential sums (numpy order).
template <int NV>
inline void bound(const TM<NV>& a, double& lo, double& hi) {
    const double n1 = a.n1();
    double off = 0.0, dpos = 0.0, dneg = 0.0;
    int k = 0;
    for (int i = 0; i < NV; ++i) {
        const double dg = a.c2[k];
        dpos += nmax(dg, 0.0);
        dneg += nmax(-dg, 0.0);
        ++k;
        for (int j = i + 1; j < NV; ++j, ++k) off += std::fabs(a.c2[k]);
    }
    double slack = 1e-13 * (std::fabs(a.c0) + n1 + off + dpos + dneg + a.rem);
    lo = dn(a.c0 - (n1 + off + dneg + a.rem + slack));
    hi = up(a.c0 + (n1 + off + dpos + a.rem + slack));
}
template <int NV>
inline double blo(const TM<NV>& a) { double l, h; bound(a, l, h); return l; }
template <int NV>
inline double bhi(const TM<NV>& a) { double l, h; bound(a, l, h); return h; }

// lamp.power = h^p and lamp.dpower = (p/2) h^(p-1); p must be 2 or 3 (D4: otherwise rem = NaN)
template <int NV>
inline TM<NV> lpower(const TM<NV>& h, int p) {
    if (p != 2 && p != 3) { TM<NV> r = tm_zero<NV>(); r.rem = QNAN; return r; }
    TM<NV> h2 = jmul(h, h);
    return p == 2 ? h2 : jmul(h2, h);
}
template <int NV>
inline TM<NV> ldpower(const TM<NV>& h, int p) {
    if (p != 2 && p != 3) { TM<NV> r = tm_zero<NV>(); r.rem = QNAN; return r; }
    return p == 2 ? h : jscale(jmul(h, h), 1.5);
}

// lamp.P: the exponent from the environment variable LAM_P ("2" or "3"; unset means 2, as lamp.py).
// Returns 0 for any other value (the caller must refuse to run).
inline int lam_p_env() {
    const char* s = std::getenv("LAM_P");
    if (s == nullptr) return 2;
    if (s[0] == '2' && s[1] == 0) return 2;
    if (s[0] == '3' && s[1] == 0) return 3;
    return 0;
}

}  // namespace l5n
