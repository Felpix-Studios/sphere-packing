#include <cmath>
extern thread_local unsigned scale_warning;
// Degree-2 Taylor models in 6 box variables, one box per object. Port of tmjet.py with NV = 6.
//
// A TM represents f on a box by f(c + r t) in c0 + c1.t + t^T c2 t + [-rem, rem], t in [-1, 1]^6, with
// c2 indexed by the 21 monomials t_k t_l, k <= l, in numpy.triu_indices(6) order.
//
// Remainder charges (preprint, Sections 10.2 to 10.4). RND pays for
// coefficient rounding. INFL covers relative losses in computing the charges.
// The scale guards bound amplification of absolute losses before the next
// update adds TINY = 2^-250. A failed guard invalidates the computation.
// A failed domain test or a nonfinite endpoint cannot certify a bound.
#pragma once
#include "fp.hpp"

namespace l4 {

inline constexpr int NV = 6;
inline constexpr int NC = 21;
inline constexpr double RND = 1e-15;
inline constexpr double INFL = 1.0 + 1e-10;
inline constexpr double TINY = 0x1p-250;

struct Tri {
    int iu[NC], ju[NC];
    bool diag[NC];
    constexpr Tri() : iu{}, ju{}, diag{} {
        int k = 0;
        for (int i = 0; i < NV; ++i)
            for (int j = i; j < NV; ++j) { iu[k] = i; ju[k] = j; diag[k] = (i == j); ++k; }
    }
};
inline constexpr Tri TRI{};

struct TM {
    double c0;
    double c1[NV];
    double c2[NC];
    double rem;
    // Cached coefficient 1-norms. Every function that builds a TM calls fin() after the last change to c1 or c2;
    // rem and c0 are not part of them. The sums use a tree / four accumulators instead of numpy's sequential
    // order (shorter dependency chains). Rigour does not depend on the order: a float sum of n <= 21 nonnegative
    // terms has relative error < 21 u < 3e-15, and every remainder or bound that uses these norms carries a
    // relative margin of at least 1e-13 (the INFL factor 1 + 1e-10 on rem, the 1e-13 slack in bound(), INFL in
    // split_bound). Results therefore differ from tmjet.py in the last bits, never in validity.
    double n1c, n2c;
    double n1() const { return n1c; }
    double n2() const { return n2c; }
    double cnorm() const { return (std::fabs(c0) + n1c) + n2c; }
    void fin() {
        n1c = ((std::fabs(c1[0]) + std::fabs(c1[1])) + (std::fabs(c1[2]) + std::fabs(c1[3]))) + (std::fabs(c1[4]) + std::fabs(c1[5]));
        double s0 = 0, s1 = 0, s2 = 0, s3 = 0;
        for (int k = 0; k < 20; k += 4) {
            s0 += std::fabs(c2[k]); s1 += std::fabs(c2[k + 1]); s2 += std::fabs(c2[k + 2]); s3 += std::fabs(c2[k + 3]);
        }
        n2c = ((s0 + s1) + (s2 + s3)) + std::fabs(c2[20]);
    }
};

inline TM tm_zero() { TM r; r.c0 = 0; for (int k = 0; k < NV; ++k) r.c1[k] = 0; for (int k = 0; k < NC; ++k) r.c2[k] = 0; r.rem = 0; r.n1c = 0; r.n2c = 0; return r; }

// tmjet.var: variable k on [lo, hi]
inline TM var(int k, double lo, double hi) {
    TM r = tm_zero();
    double c = 0.5 * (lo + hi);
    c = nmin(nmax(c, lo), hi);
    r.c0 = c;
    r.c1[k] = up(nmax(c - lo, hi - c));
    r.fin();
    return r;
}

// tmjet.const: a constant in [clo, chi]
inline TM cst(double clo, double chi) {
    TM r = tm_zero();
    double c = 0.5 * (clo + chi);
    r.c0 = c;
    r.rem = (clo == chi) ? 0.0 : up(nmax(c - clo, chi - c));
    return r;
}
inline TM cst(double c) { return cst(c, c); }

inline TM jadd(const TM& a, const TM& b) {
    TM r;
    r.c0 = a.c0 + b.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c1[k] + b.c1[k];
    for (int k = 0; k < NC; ++k) r.c2[k] = a.c2[k] + b.c2[k];
    r.rem = (a.rem + b.rem + RND * (a.cnorm() + b.cnorm())) * INFL + TINY;
    r.fin();
    return r;
}
inline TM jsub(const TM& a, const TM& b) {
    TM r;
    r.c0 = a.c0 - b.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c1[k] - b.c1[k];
    for (int k = 0; k < NC; ++k) r.c2[k] = a.c2[k] - b.c2[k];
    r.rem = (a.rem + b.rem + RND * (a.cnorm() + b.cnorm())) * INFL + TINY;
    r.fin();
    return r;
}
inline TM jneg(const TM& a) {
    TM r;
    r.c0 = -a.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = -a.c1[k];
    for (int k = 0; k < NC; ++k) r.c2[k] = -a.c2[k];
    r.rem = a.rem;
    r.n1c = a.n1c;          // |-x| = |x|: same sums
    r.n2c = a.n2c;
    return r;
}
// multiply by the float c
inline TM jscale(const TM& a, double c) {
    TM r;
    double ac = std::fabs(c);
    if (!(ac==0 || ac>=0x1p-900)) scale_warning |= 2u;
    r.rem = (ac * a.rem + RND * ac * a.cnorm()) * INFL + TINY;
    r.c0 = a.c0 * c;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c1[k] * c;
    for (int k = 0; k < NC; ++k) r.c2[k] = a.c2[k] * c;
    r.fin();
    return r;
}
// multiply by a constant known to lie in [clo, chi]
inline TM jscale_iv(const TM& a, double clo, double chi) {
    double c = 0.5 * (clo + chi);
    double w = up(nmax(c - clo, chi - c));
    TM r = jscale(a, c);
    r.rem = (r.rem + w * (a.cnorm() + a.rem)) * INFL + TINY;
    return r;
}

inline TM jmul(const TM& a, const TM& b) {
    // A factor that is an exact constant (no t terms, rem = 0): the general formula reduces to jscale (the a0*0
    // terms vanish and the remainder becomes |c| a.rem + RND |c| cnorm(a), equal up to the rounding order of one
    // product, which the INFL margin covers), so take the short path.
    if (b.n1c == 0 && b.n2c == 0 && b.rem == 0) return jscale(a, b.c0);
    if (a.n1c == 0 && a.n2c == 0 && a.rem == 0) return jscale(b, a.c0);
    double n1a = a.n1(), n2a = a.n2(), n1b = b.n1(), n2b = b.n2();
    double A0 = std::fabs(a.c0), B0 = std::fabs(b.c0);
    TM r;
    r.c0 = a.c0 * b.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = a.c0 * b.c1[k] + b.c0 * a.c1[k];
    // c2 in triu order: (0,0), (0,1), ..., (0,5), (1,1), ...; same expression and order as tmjet.jmul
    {
        int k = 0;
        for (int i = 0; i < NV; ++i) {
            const double ai = a.c1[i], bi = b.c1[i];
            r.c2[k] = a.c0 * b.c2[k] + b.c0 * a.c2[k] + ai * bi;      // diagonal: OFF = 0
            ++k;
            for (int j = i + 1; j < NV; ++j, ++k)
                r.c2[k] = a.c0 * b.c2[k] + b.c0 * a.c2[k] + ai * b.c1[j] + a.c1[j] * bi;
        }
    }
    double na = A0 + n1a + n2a, nb = B0 + n1b + n2b;
    if (!(na==0 || na>=0x1p-900 || nb<=0x1p100)) scale_warning |= 1u;
    double rem = a.rem * (nb + b.rem) + b.rem * na + n1a * n2b + n2a * n1b + n2a * n2b + RND * na * nb;
    r.rem = rem * INFL + TINY;
    r.fin();
    return r;
}

inline double split_bound(const TM& a) { return (a.n1() + a.n2() + a.rem) * INFL; }

inline TM jrecip(const TM& a, bool& bad) {
    double n1 = a.n1(), n2 = a.n2();
    double B = (n1 + n2 + a.rem) * INFL;
    double A0 = std::fabs(a.c0);
    bool b = !(A0 > B * (1.0 + 1e-9));
    if (b) bad = true;
    double a0 = b ? 1.0 : a.c0;
    if (!(std::fabs(a0)>=0x1p-300 && std::fabs(a0)<=0x1p300)) scale_warning |= 4u;
    A0 = b ? 1.0 : A0;
    B = b ? 0.0 : B;
    double r0 = 1.0 / a0;
    TM s;
    s.c0 = 0.0;
    for (int k = 0; k < NV; ++k) s.c1[k] = a.c1[k] * r0;
    for (int k = 0; k < NC; ++k) s.c2[k] = a.c2[k] * r0;
    s.rem = (std::fabs(r0) * a.rem + 4 * RND * std::fabs(r0) * (n1 + n2)) * INFL + TINY;
    s.fin();
    double tau = B / A0 * (1.0 + 1e-12);
    TM p = jmul(s, s);
    TM q;
    q.c0 = 1.0 - s.c0 + p.c0;
    for (int k = 0; k < NV; ++k) q.c1[k] = p.c1[k] - s.c1[k];
    for (int k = 0; k < NC; ++k) q.c2[k] = p.c2[k] - s.c2[k];
    q.fin();
    q.rem = (s.rem + p.rem + RND * (1.0 + s.cnorm() + p.cnorm()) + tau * tau * tau / (1.0 - tau)) * INFL + TINY;
    TM out = jscale(q, r0);
    out.rem = (out.rem + 4 * RND * std::fabs(r0) * (q.cnorm() + q.rem)) * INFL + TINY;
    if (b) out.rem = 0.0;
    return out;
}

inline TM jsqrt(const TM& a, bool& bad) {
    double n1 = a.n1(), n2 = a.n2();
    double B = (n1 + n2 + a.rem) * INFL;
    bool b = !(a.c0 > B * (1.0 + 1e-9));
    if (b) bad = true;
    double a0 = b ? 1.0 : a.c0;
    if (!(std::fabs(a0)>=0x1p-300 && std::fabs(a0)<=0x1p300)) scale_warning |= 4u;
    B = b ? 0.0 : B;
    double r0 = 1.0 / a0;
    TM s;
    s.c0 = 0.0;
    for (int k = 0; k < NV; ++k) s.c1[k] = a.c1[k] * r0;
    for (int k = 0; k < NC; ++k) s.c2[k] = a.c2[k] * r0;
    s.rem = (std::fabs(r0) * a.rem + 4 * RND * std::fabs(r0) * (n1 + n2)) * INFL + TINY;
    s.fin();
    double tau = B / a0 * (1.0 + 1e-12);
    TM p = jmul(s, s);
    double omt = 1.0 - tau;
    double R = tau * tau * tau / (16.0 * (omt * omt) * std::sqrt(omt)) * (1.0 + 1e-9);
    TM q;
    q.c0 = 1.0 + 0.5 * s.c0 - 0.125 * p.c0;
    for (int k = 0; k < NV; ++k) q.c1[k] = 0.5 * s.c1[k] - 0.125 * p.c1[k];
    for (int k = 0; k < NC; ++k) q.c2[k] = 0.5 * s.c2[k] - 0.125 * p.c2[k];
    q.fin();
    q.rem = (0.5 * s.rem + 0.125 * p.rem + RND * (1.0 + s.cnorm() + p.cnorm()) + R) * INFL + TINY;
    double g = std::sqrt(a0);
    TM out = jscale(q, g);
    out.rem = (out.rem + 4 * RND * g * (q.cnorm() + q.rem)) * INFL + TINY;
    if (b) out.rem = 0.0;
    return out;
}

// atan(a0 + abar) = atan(a0) + abar/(1 + a0^2) - a0 abar^2/(1 + a0^2)^2 + R, |R| <= B^3/3
inline TM jatan(const TM& a) {
    double B = split_bound(a);
    if (!(B<=0x1p80 && std::fabs(a.c0)<=0x1p80)) scale_warning |= 8u;
    double lo, hi;
    atan_bounds(a.c0, lo, hi);
    double v = 0.5 * (lo + hi);
    double w = up(nmax(v - lo, hi - v));
    double d = 1.0 / (1.0 + a.c0 * a.c0);
    TM s = a;
    s.c0 = 0.0;
    TM p = jmul(s, s);
    double k1 = d, k2 = -a.c0 * d * d;
    double ak1 = std::fabs(k1), ak2 = std::fabs(k2);
    double rem = (ak1 * s.rem + ak2 * p.rem + 8 * RND * (ak1 * s.cnorm() + ak2 * p.cnorm())
                  + 8 * RND * (ak1 * B + ak2 * B * B) + B * B * B / 3.0 * (1.0 + 1e-9) + w
                  + RND * (std::fabs(v) + std::fabs(k2 * p.c0)));
    TM r;
    r.c0 = v + k2 * p.c0;
    for (int k = 0; k < NV; ++k) r.c1[k] = k1 * s.c1[k] + k2 * p.c1[k];
    for (int k = 0; k < NC; ++k) r.c2[k] = k1 * s.c2[k] + k2 * p.c2[k];
    r.rem = rem * INFL + TINY;
    r.fin();
    return r;
}

// (lo, hi) enclosing the range on the box; uses t_k^2 in [0, 1].
inline void bound(const TM& a, double& lo, double& hi) {
    // Sums in a fixed tree order instead of numpy's sequential order; the 1e-13 relative slack below covers the
    // rounding of any summation order (< 21 u relative).
    const double n1 = a.n1();
    double o0 = 0, o1 = 0, p0 = 0, p1 = 0, m0 = 0, m1 = 0;
    int k = 0;
    for (int i = 0; i < NV; ++i) {
        const double dg = a.c2[k];
        if (i & 1) { p1 += nmax(dg, 0.0); m1 += nmax(-dg, 0.0); } else { p0 += nmax(dg, 0.0); m0 += nmax(-dg, 0.0); }
        ++k;
        for (int j = i + 1; j < NV; ++j, ++k) { if (j & 1) o1 += std::fabs(a.c2[k]); else o0 += std::fabs(a.c2[k]); }
    }
    const double off = o0 + o1, dpos = p0 + p1, dneg = m0 + m1;
    double slack = 1e-13 * (std::fabs(a.c0) + n1 + off + dpos + dneg + a.rem);
    lo = dn(a.c0 - (n1 + off + dneg + a.rem + slack));
    hi = up(a.c0 + (n1 + off + dpos + a.rem + slack));
}
inline double blo(const TM& a) { double l, h; bound(a, l, h); return l; }
inline double bhi(const TM& a) { double l, h; bound(a, l, h); return h; }

// lam_p = h^p and (p/2) h^(p-1) (lamp.power, lamp.dpower)
inline TM lpower(const TM& h, int p) { TM h2 = jmul(h, h); return p == 2 ? h2 : jmul(h2, h); }
inline TM ldpower(const TM& h, int p) { return p == 2 ? h : jscale(jmul(h, h), 1.5); }

}  // namespace l4
