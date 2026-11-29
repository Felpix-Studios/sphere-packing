#include "order_stat.hpp"

#include <flint/arb.h>
#include <flint/fmpz.h>

#include <cmath>
#include <cstdio>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <string_view>
#include <tuple>

#include "d4common.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "pynum.hpp"
#include "util.hpp"
#include "exact.hpp"

namespace d4::os {

namespace {

const double INF = std::numeric_limits<double>::infinity();
const Q RSQ(3, 2);

double nxt(double x) { return std::nextafter(x, INF); }

double maxabs(const py::T3& B) {
    double m = 0.0;
    bool first = true;
    for (double x : B.a) {
        double a = std::fabs(x);
        if (first || a > m) m = a;
        first = false;
    }
    return m;
}

double tmax(const py::T3& B) {
    double m = B.a[0];
    for (double x : B.a)
        if (x > m) m = x;
    return m;
}

Q q_max(const std::vector<Q>& v) {
    Q m = v[0];
    for (size_t i = 1; i < v.size(); i++)
        if (v[i] > m) m = v[i];
    return m;
}

std::string f_fixed(double x, int digits) { return py::format_f(x, digits); }
std::string f_exp(double x, int digits) { return py::format_e(x, digits); }

double round2(double x) {
    char buf[64];
    std::snprintf(buf, sizeof buf, "%.2f", x);
    return std::strtod(buf, nullptr);
}

}  // namespace

static Q q_from_u128(unsigned __int128 x) {
    fmpz_t z;
    fmpz_init(z);
    fmpz_set_ui(z, (ulong)(x >> 64));
    fmpz_mul_2exp(z, z, 64);
    fmpz_add_ui(z, z, (ulong)x);
    Q r = Q::from_fmpz(z);
    fmpz_clear(z);
    return r;
}

// Fr(idx, 1 << lvl); the depth limits of the checkers keep lvl far below 120.
Q dyadic(unsigned __int128 idx, int lvl) {
    if (lvl < 0 || lvl > 120) throw py::OverflowError("dyadic level out of range");
    return q_from_u128(idx) / Q(2).pow(lvl);
}


const Arb& PI_ARB() {
    static Arb v = [] { Arb r; arb_const_pi(r.v, 200); return r; }();
    return v;
}

const Arb& R_ARB() {
    static Arb v = [] {
        Arb r, three_halves = Arb::from_fmpq(RSQ);
        arb_sqrt(r.v, three_halves.v, 200);
        return r;
    }();
    return v;
}

Arb arb_from_fr(const Q& x) { return Arb::from_fmpq(x); }

Q arb_upper_fr(const Arb& x) {
    if (!x.is_finite()) fail("non-finite Arb ball: " + x.str());
    double u = x.upper().to_double();
    if (!std::isfinite(u)) fail("non-finite upper endpoint: " + py::float_repr(u));
    while (!(Arb::from_double(u) >= x)) u = nxt(u);
    return Q::from_double(u);
}

double arb_lower_float(const Arb& x) {
    if (!x.is_finite()) return -INF;
    double lo = x.lower().to_double();
    if (!std::isfinite(lo)) return -INF;
    while (!(Arb::from_double(lo) <= x)) lo = std::nextafter(lo, -INF);
    return lo;
}

// ---------------------------------------------------------------------------
// Exact rational linear algebra: LDL^T PSD verification
// ---------------------------------------------------------------------------
std::pair<bool, std::vector<Q>> ldl_psd_exact(const Matrix& M) {
    size_t n = M.size();
    Matrix A = M;
    std::vector<Q> pivots;
    for (size_t k = 0; k < n; k++) {
        Q p = A[k][k];
        if (p < Q(0)) return {false, pivots};
        if (p.is_zero()) {
            for (size_t i = k + 1; i < n; i++)
                if (!A[i][k].is_zero()) return {false, pivots};
            pivots.push_back(p);
            continue;
        }
        pivots.push_back(p);
        for (size_t i = k + 1; i < n; i++) {
            Q aik = A[i][k];
            if (!aik.is_zero()) {
                Q f = aik / p;
                for (size_t j = i; j < n; j++) {
                    A[i][j] -= f * A[k][j];
                    if (j != i) A[j][i] = A[i][j];
                }
            }
        }
    }
    return {true, pivots};
}

// ---------------------------------------------------------------------------
// Exact polynomials and Bernstein conversions (pure Fraction arithmetic)
// ---------------------------------------------------------------------------
Poly poly_mul(const Poly& p, const Poly& q) {
    Poly out(p.size() + q.size() - 1, Q(0));
    for (size_t i = 0; i < p.size(); i++)
        if (!p[i].is_zero())
            for (size_t j = 0; j < q.size(); j++)
                if (!q[j].is_zero()) out[i + j] += p[i] * q[j];
    return out;
}

Poly poly_add(const Poly& p, const Poly& q, const Q& cp, const Q& cq) {
    size_t n = std::max(p.size(), q.size());
    Poly out(n, Q(0));
    for (size_t i = 0; i < p.size(); i++) out[i] += cp * p[i];
    for (size_t i = 0; i < q.size(); i++) out[i] += cq * q[i];
    return out;
}

std::vector<Poly> cheb_T_series(const Q& alpha, const Q& beta, int n) {
    std::vector<Poly> res{Poly{Q(1)}};
    if (n >= 1) res.push_back(Poly{alpha, beta});
    for (int i = 2; i <= n; i++)
        res.push_back(poly_add(poly_mul(Poly{Q(2) * alpha, Q(2) * beta}, res.back()), res[res.size() - 2], Q(1), Q(-1)));
    return res;
}

std::vector<Poly> gegen_G_series(const Q& alpha, const Q& beta, int D) {
    std::vector<Poly> U{Poly{Q(1)}};
    if (D >= 1) U.push_back(Poly{Q(2) * alpha, Q(2) * beta});
    for (int i = 2; i <= D; i++)
        U.push_back(poly_add(poly_mul(Poly{Q(2) * alpha, Q(2) * beta}, U.back()), U[U.size() - 2], Q(1), Q(-1)));
    std::vector<Poly> out;
    for (size_t k = 0; k < U.size(); k++) {
        Poly p;
        for (const Q& c : U[k]) p.push_back(c / Q((long)k + 1));
        out.push_back(p);
    }
    return out;
}

static Q comb_q(long n, long k) {
    fmpz_t z;
    fmpz_init(z);
    fmpz_bin_uiui(z, (ulong)n, (ulong)k);
    Q r = Q::from_fmpz(z);
    fmpz_clear(z);
    return r;
}

std::vector<Q> power_to_bernstein(const Poly& p, int deg) {
    Poly c = p;
    while ((int)c.size() < deg + 1) c.push_back(Q(0));
    std::vector<Q> out;
    for (int i = 0; i <= deg; i++) {
        Q s(0);
        for (int j = 0; j <= i; j++) s += comb_q(i, j) / comb_q(deg, j) * c[(size_t)j];
        out.push_back(s);
    }
    return out;
}

std::vector<Q> poly_reparam_bernstein(const Poly& p, const Q& a, const Q& b) {
    int deg = (int)p.size() - 1;
    Poly lin{a, b - a};
    Poly q{p.back()};
    for (int k = deg - 1; k >= 0; k--) q = poly_add(poly_mul(q, lin), Poly{p[(size_t)k]});
    return power_to_bernstein(q, deg);
}

// ---------------------------------------------------------------------------
// Rigorous 200-bit Arb cap volume S(d) and pair overlap Pi(h1, h2, u)
// ---------------------------------------------------------------------------
Arb S_arb(const Q& d) {
    if (d * d >= Q(6)) return Arb(0);
    Arb h = arb_from_fr(d) / 2;
    Arb r2 = arb_from_fr(RSQ);
    Arb rad = (r2 - h * h).sqrt();
    Arb term1 = (3 * r2 * r2 / 8) * (h / R_ARB()).acos();
    Arb term2 = (h / 8) * (5 * r2 - 2 * h * h) * rad;
    return (4 * PI_ARB() / 3) * (term1 - term2);
}

static Arb G_arb(const Arb& h, const Arb& x) {
    Arb tx = exact::arb_tan(x);
    Arb r2 = arb_from_fr(RSQ);
    return r2 * r2 * x - 2 * r2 * h * h * tx + pow(h, 4) * (tx + pow(tx, 3) / 3);
}

Arb Pi_arb(const Q& d1, const Q& d2, const Q& u) {
    if (d1 * d1 >= Q(6) || d2 * d2 >= Q(6) || u <= Q(-1) || u >= Q(1)) return Arb(0);
    Arb h1 = arb_from_fr(d1) / 2;
    Arb h2 = arb_from_fr(d2) / 2;
    Arb ua = arb_from_fr(u);
    Arb g = ua.acos();
    Arb a1 = (h1 / R_ARB()).acos();
    Arb a2 = (h2 / R_ARB()).acos();
    Arb L = exact::arb_max(-a1, g - a2);
    Arb U = exact::arb_min(a1, g + a2);
    if (!(L < U)) return Arb(0);
    Arb sin_g = (1 - ua * ua).sqrt();
    Arb pc = Arb::atan2(h2 - h1 * ua, h1 * sin_g);
    pc = exact::arb_min(exact::arb_max(pc, L), U);
    Arb val = (PI_ARB() / 4) * (G_arb(h2, pc - g) - G_arb(h2, L - g) + G_arb(h1, U) - G_arb(h1, pc));
    return exact::arb_max(val, Arb(0));
}

double Pi_float_fast(double d1, double d2, double u) {
    if (d1 * d1 >= 6.0 || d2 * d2 >= 6.0 || u <= -1.0 || u >= 1.0) return 0.0;
    double h1 = d1 * 0.5, h2 = d2 * 0.5;
    double R = py::sqrt(1.5);
    double g = d4::acos(u);
    double a1 = d4::acos(h1 / R), a2 = d4::acos(h2 / R);
    double L = d4::pymax(-a1, g - a2);
    double U = d4::pymin(a1, g + a2);
    if (L >= U) return 0.0;
    double pc = d4::atan2(h2 - h1 * u, h1 * py::sqrt(1.0 - u * u));
    pc = d4::pymax(L, d4::pymin(U, pc));
    auto G = [](double h, double x) {
        double t = d4::tan(x);
        return 2.25 * x - 3.0 * h * h * t + py::pow(h, 4.0) * (t + t * t * t / 3.0);
    };
    return d4::pymax(0.0, (d4::PI * 0.25) * (G(h2, pc - g) - G(h2, L - g) + G(h1, U) - G(h1, pc)));
}

std::optional<std::array<Arb, 4>> Pi_grad_bounds_arb(const Q& d0, const Q& d1, const Q& e0, const Q& e1, const Q& u0,
                                                     const Q& u1) {
    if (d1 * d1 >= Q(6) || e1 * e1 >= Q(6) || u0 <= Q(0) || u1 >= Q(1)) return std::nullopt;
    Arb pi0 = Pi_arb(d1, e1, u0);
    if (!(pi0 > 0)) return std::nullopt;
    Arb D_iv = arb_from_fr(d0).union_(arb_from_fr(d1));
    Arb E_iv = arb_from_fr(e0).union_(arb_from_fr(e1));
    Arb U_iv = arb_from_fr(u0).union_(arb_from_fr(u1));
    Arb h1 = D_iv / 2, h2 = E_iv / 2;
    Arb r2 = arb_from_fr(RSQ);
    Arb g = U_iv.acos();
    Arb a1 = (h1 / R_ARB()).acos();
    Arb a2 = (h2 / R_ARB()).acos();
    Arb L = g - a2;
    Arb U = a1;
    if (!(L > -a1 && U < g + a2 && L < U)) return std::nullopt;
    Arb sin_g = (1 - U_iv * U_iv).sqrt();
    Arb pc = Arb::atan2(h2 - h1 * U_iv, h1 * sin_g);
    if (!(L < pc && pc < U)) return std::nullopt;
    Arb p0_sq = (D_iv * D_iv + E_iv * E_iv - 2 * D_iv * E_iv * U_iv) / (4 * (1 - U_iv * U_iv));
    if (!(p0_sq < r2)) return std::nullopt;

    auto H = [&](const Arb& h, const Arb& x) {
        Arb t = exact::arb_tan(x);
        return r2 * t - h * h * (t + pow(t, 3) / 3);
    };

    Arb neg_dd = (PI_ARB() / 2) * h1 * (H(h1, U) - H(h1, pc));
    Arb neg_de = (PI_ARB() / 2) * h2 * (H(h2, pc - g) - H(h2, L - g));
    Arb pos_du = (PI_ARB() / (4 * sin_g)) * pow(r2 - p0_sq, 2);
    return std::array<Arb, 4>{pi0, neg_dd, neg_de, pos_du};
}

std::array<double, 3> Pi_grad_float_fast(double d1, double d2, double u) {
    if (d1 * d1 >= 6.0 || d2 * d2 >= 6.0 || u <= 0.0 || u >= 1.0) return {0.0, 0.0, 0.0};
    double h1 = d1 * 0.5, h2 = d2 * 0.5;
    double R = py::sqrt(1.5);
    double g = d4::acos(u);
    double a1 = d4::acos(h1 / R), a2 = d4::acos(h2 / R);
    double L = g - a2, U = a1;
    if (!(L > -a1 && U < g + a2 && L < U)) return {0.0, 0.0, 0.0};
    double sin_g = py::sqrt(1.0 - u * u);
    double pc = d4::atan2(h2 - h1 * u, h1 * sin_g);
    if (!(L < pc && pc < U)) return {0.0, 0.0, 0.0};
    double p0_sq = py::div(d1 * d1 + d2 * d2 - 2.0 * d1 * d2 * u, 4.0 * (1.0 - u * u));
    if (p0_sq >= 1.5) return {0.0, 0.0, 0.0};

    auto H = [](double h, double x) {
        double t = d4::tan(x);
        return 1.5 * t - h * h * (t + t * t * t / 3.0);
    };

    double neg_dd = (d4::PI * 0.5) * h1 * (H(h1, U) - H(h1, pc));
    double neg_de = (d4::PI * 0.5) * h2 * (H(h2, pc - g) - H(h2, L - g));
    double pos_du = py::div(d4::PI, 4.0 * sin_g) * py::pow(1.5 - p0_sq, 2.0);
    return {d4::pymax(0.0, neg_dd), d4::pymax(0.0, neg_de), d4::pymax(0.0, pos_du)};
}

py::T3 clip_bernstein_u_right(const py::T3& B, double lam_up) {
    int D = B.n[2] - 1;
    double om = 1.0 - lam_up;
    py::T3 out(B.n[0], B.n[1], B.n[2]);
    std::vector<double> cur(B.a);               // current polynomial pieces, last-axis length shrinks
    int len = B.n[2];
    auto get = [&](const std::vector<double>& v, int i, int j, int k, int l) {
        return v[((size_t)i * (size_t)B.n[1] + (size_t)j) * (size_t)l + (size_t)k];
    };
    for (int i = 0; i < B.n[0]; i++)
        for (int j = 0; j < B.n[1]; j++) out(i, j, 0) = get(cur, i, j, 0, len);
    for (int step = 1; step <= D; step++) {
        int nl = len - 1;
        std::vector<double> nxtv((size_t)B.n[0] * (size_t)B.n[1] * (size_t)nl);
        for (int i = 0; i < B.n[0]; i++)
            for (int j = 0; j < B.n[1]; j++)
                for (int k = 0; k < nl; k++)
                    nxtv[((size_t)i * (size_t)B.n[1] + (size_t)j) * (size_t)nl + (size_t)k] =
                        om * get(cur, i, j, k, len) + lam_up * get(cur, i, j, k + 1, len);
        cur.swap(nxtv);
        len = nl;
        for (int i = 0; i < B.n[0]; i++)
            for (int j = 0; j < B.n[1]; j++) out(i, j, step) = get(cur, i, j, 0, len);
    }
    return out;
}

Q amax_fr(const Q& d1, const Q& d2) { return (d1 * d1 + d2 * d2 - Q(4)) / (Q(2) * d1 * d2); }

std::pair<py::T3, py::T3> split_bernstein_3d(const py::T3& B, int axis) {
    int n = B.n[axis] - 1;
    py::T3 left(B.n[0], B.n[1], B.n[2]), right(B.n[0], B.n[1], B.n[2]);
    // slices along `axis`: view the tensor as lines
    int o1 = axis == 0 ? 1 : 0, o2 = axis == 2 ? 1 : 2;
    for (int a = 0; a < B.n[o1]; a++)
        for (int b = 0; b < B.n[o2]; b++) {
            auto idx = [&](int pos, int& i, int& j, int& k) {
                int v[3];
                v[axis] = pos; v[o1] = a; v[o2] = b;
                i = v[0]; j = v[1]; k = v[2];
            };
            std::vector<double> cur((size_t)n + 1);
            for (int p = 0; p <= n; p++) { int i, j, k; idx(p, i, j, k); cur[(size_t)p] = B(i, j, k); }
            std::vector<double> lft{cur[0]}, rgt{cur[(size_t)n]};
            for (int it = 0; it < n; it++) {
                std::vector<double> nv(cur.size() - 1);
                for (size_t p = 0; p + 1 < cur.size(); p++) nv[p] = (cur[p] + cur[p + 1]) * 0.5;
                cur = nv;
                lft.push_back(cur.front());
                rgt.push_back(cur.back());
            }
            for (int p = 0; p <= n; p++) {
                int i, j, k;
                idx(p, i, j, k);
                left(i, j, k) = lft[(size_t)p];
                right(i, j, k) = rgt[(size_t)(n - p)];
            }
        }
    return {left, right};
}

// ---------------------------------------------------------------------------
// 3D pair inequality
// ---------------------------------------------------------------------------
namespace {

struct Memo {
    struct Less {
        bool operator()(const std::tuple<Q, Q, Q>& a, const std::tuple<Q, Q, Q>& b) const { return a < b; }
    };
    std::map<std::tuple<Q, Q, Q>, double, Less> m;
};

struct PairEntry {
    unsigned __int128 i1, i2, i3;
    int n1, n2, n3;
    py::T3 B;
    double err;
    int depth;
};

}  // namespace

PairInfo verify_pair_inequality(const std::vector<Matrix>& A, int D, int r, const Q& dmax, const Q& theta,
                                long max_boxes, int max_depth, const PairPanels* panels) {
    double t0 = util::now();
    // Map s in [0, 1] -> d = 2 + (dmax - 2)*s -> x = -1 + 2*s
    // panels != nullptr is the source-rewritten checker of verify_cc27.verify: radial panels (lo, hi) per variable, the
    // initial coefficients start at the residual floor and umax = amax(panel_first[1], panel_second[1]).
    const Q p1lo = panels ? panels->first_lo : Q(2), p1hi = panels ? panels->first_hi : dmax;
    const Q p2lo = panels ? panels->second_lo : Q(2), p2hi = panels ? panels->second_hi : dmax;
    Q umax = panels ? amax_fr(p1hi, p2hi) : amax_fr(dmax, dmax);
    std::vector<std::vector<Q>> Ts, Ts2, Gs;
    if (panels) {
        auto radial_bernstein = [&](const Q& lo, const Q& hi) {
            std::vector<std::vector<Q>> out;
            for (const Poly& p : cheb_T_series(Q(-1) + Q(2) * (lo - Q(2)) / (dmax - Q(2)), Q(2) * (hi - lo) / (dmax - Q(2)), r)) out.push_back(power_to_bernstein(p, r));
            return out;
        };
        Ts = radial_bernstein(p1lo, p1hi);
        Ts2 = radial_bernstein(p2lo, p2hi);
    } else {
        for (const Poly& p : cheb_T_series(Q(-1), Q(2), r)) Ts.push_back(power_to_bernstein(p, r));
        Ts2 = Ts;
    }
    for (const Poly& p : gegen_G_series(Q(-1), umax + Q(1), D)) Gs.push_back(power_to_bernstein(p, D));

    const size_t R1 = (size_t)r + 1, D1 = (size_t)D + 1;
    std::vector<Q> B0(R1 * R1 * D1, panels ? panels->floor_value : Q(0));
    auto B0at = [&](size_t i, size_t j, size_t l) -> Q& { return B0[(i * R1 + j) * D1 + l]; };
    for (int k = 0; k <= D; k++) {
        const Matrix& Ak = A[(size_t)k];
        const std::vector<Q>& Gk = Gs[(size_t)k];
        for (size_t a = 0; a < R1; a++) {
            const std::vector<Q>& Ta = Ts[a];
            for (size_t b = 0; b < R1; b++) {
                const Q& cab = Ak[a][b];
                if (cab.is_zero()) continue;
                const std::vector<Q>& Tb = Ts2[b];
                for (size_t i = 0; i < R1; i++) {
                    Q ci = cab * Ta[i];
                    if (ci.is_zero()) continue;
                    for (size_t j = 0; j < R1; j++) {
                        Q cij = ci * Tb[j];
                        if (cij.is_zero()) continue;
                        for (size_t l = 0; l < D1; l++) B0at(i, j, l) += cij * Gk[l];
                    }
                }
            }
        }
    }

    py::T3 Bf(r + 1, r + 1, D + 1);
    for (size_t i = 0; i < R1; i++)
        for (size_t j = 0; j < R1; j++)
            for (size_t l = 0; l < D1; l++) Bf((int)i, (int)j, (int)l) = B0at(i, j, l).to_double();
    // Rigorous initial conversion error from exact Fraction to float64
    double init_err = 0.0;
    for (size_t i = 0; i < R1; i++)
        for (size_t j = 0; j < R1; j++)
            for (size_t l = 0; l < D1; l++) {
                Q diff = B0at(i, j, l) - Q::from_double(Bf((int)i, (int)j, (int)l));
                if (diff.sign() < 0) diff = -diff;
                double df = diff.to_double();
                if (df > init_err) init_err = df;
            }
    init_err = nxt(init_err) + 1e-300;

    Arb theta_arb = arb_from_fr(theta);
    double theta_f = theta.to_double();
    double u53 = std::ldexp(1.0, -52);  // Conservative 2*eps_mach per averaging step

    auto dval1 = [&](unsigned __int128 idx, int lvl) { return p1lo + (p1hi - p1lo) * dyadic(idx, lvl); };
    auto dval2 = [&](unsigned __int128 idx, int lvl) { return p2lo + (p2hi - p2lo) * dyadic(idx, lvl); };
    auto uval = [&](unsigned __int128 idx, int lvl) { return Q(-1) + (umax + Q(1)) * dyadic(idx, lvl); };

    std::vector<PairEntry> stack;
    stack.push_back(PairEntry{0, 0, 0, 0, 0, 0, Bf, init_err, 0});
    PairInfo info;
    info.worst_margin = -INF;
    Memo memo;

    const int axis_deg[3] = {r, r, D};
    double u_scale = ((umax + Q(1)) / (dmax - Q(2))).to_double() / 3.0;
    std::vector<double> ld = r > 0 ? d4::linspace(1.0, 0.0, r + 1) : std::vector<double>{0.0};
    std::vector<double> le = ld;
    std::vector<double> lu = D > 0 ? d4::linspace(0.0, 1.0, D + 1) : std::vector<double>{0.0};

    while (!stack.empty()) {
        if (info.closed + info.dropped > max_boxes) fail("pair B&B exceeded max_boxes=" + std::to_string(max_boxes));
        PairEntry e = std::move(stack.back());
        stack.pop_back();
        Q dlo = dval1(e.i1, e.n1), dhi = dval1(e.i1 + 1, e.n1);
        Q elo = dval2(e.i2, e.n2), ehi = dval2(e.i2 + 1, e.n2);
        Q ulo = uval(e.i3, e.n3), uhi = uval(e.i3 + 1, e.n3);

        // Exact rational admissibility drop tests: symmetry d <= d' and u <= a(d, d')
        Q amax_hi = amax_fr(dhi, ehi);
        if (dlo > ehi || ulo > amax_hi) {
            info.dropped++;
            continue;
        }

        // Sound right-clipping on u when box straddles u = a(d_hi, e_hi)
        py::T3 Bc;
        Q u_clip;
        double cerr;
        const py::T3& B = e.B;
        const double err = e.err;
        if (uhi > amax_hi) {
            Q lam_ex = (amax_hi - ulo) / (uhi - ulo);
            double lam_up = lam_ex.to_double();
            while (lam_up < 1.0 && Q::from_double(lam_up) < lam_ex) lam_up = nxt(lam_up);
            if (lam_up < 1.0) {
                Bc = clip_bernstein_u_right(B, lam_up);
                u_clip = ulo + Q::from_double(lam_up) * (uhi - ulo);
                double clip_step = D * (8.0 * std::ldexp(1.0, -53)) * (maxabs(B) + err) * 1.05 + 1e-300;
                cerr = nxt(err + clip_step);
            } else {
                Bc = B; u_clip = uhi; cerr = err;
            }
        } else {
            Bc = B; u_clip = uhi; cerr = err;
        }

        // Rigorous float64 upper bound on K over admissible part of this box
        double kub = nxt(tmax(Bc) + cerr);
        if (kub <= 0.0) {
            info.closed++;
            if (kub > info.worst_margin) info.worst_margin = kub;
            continue;
        }

        // Heuristic precheck before invoking 200-bit Arb (Arb alone decides closure)
        double dhi_f = dhi.to_double(), ehi_f = ehi.to_double(), ulo_f = ulo.to_double();
        double pf = theta_f * Pi_float_fast(dhi_f, ehi_f, ulo_f);
        if (kub <= pf + 1e-12) {
            auto key = std::make_tuple(dhi, ehi, ulo);
            auto hit = memo.m.find(key);
            if (hit == memo.m.end()) {
                double v = arb_lower_float(theta_arb * Pi_arb(dhi, ehi, ulo));
                hit = memo.m.emplace(key, v).first;
                info.arb_calls++;
            }
            double rhs_lo = hit->second;
            if (kub <= rhs_lo) {
                info.closed++;
                double diff_m = kub - rhs_lo;
                if (diff_m > info.worst_margin) info.worst_margin = diff_m;
                continue;
            }
        }

        // First-order linear minorant closure on smooth Pi > 0 boxes (float precheck, Arb certifies)
        if (pf > 0.0 && ulo > Q(0) && r > 0 && D > 0) {
            auto g = Pi_grad_float_fast(dhi_f, ehi_f, ulo_f);
            double g_dd = g[0], g_de = g[1], g_du = g[2];
            if (g_du > 0.0) {
                double sx = theta_f * g_dd * (dhi - dlo).to_double();
                double sy = theta_f * g_de * (ehi - elo).to_double();
                double sz = theta_f * g_du * (u_clip - ulo).to_double();
                double best = -INF;
                bool first = true;
                for (int i = 0; i <= r; i++)
                    for (int j = 0; j <= r; j++)
                        for (int l = 0; l <= D; l++) {
                            double sub_f = (sx * ld[(size_t)i] + sy * le[(size_t)j]) + sz * lu[(size_t)l];
                            double v = Bc(i, j, l) - sub_f;
                            if (first || v > best) best = v;
                            first = false;
                        }
                if (best <= pf + 1e-9) {
                    auto gb = Pi_grad_bounds_arb(dlo, dhi, elo, ehi, ulo, u_clip);
                    info.arb_calls++;
                    if (gb) {
                        const Arb& pi0 = (*gb)[0];
                        const Arb& neg_dd = (*gb)[1];
                        const Arb& neg_de = (*gb)[2];
                        const Arb& pos_du = (*gb)[3];
                        double pi_lo = arb_lower_float(theta_arb * pi0);
                        double cd = d4::pymax(0.0, arb_lower_float(theta_arb * neg_dd * arb_from_fr(dhi - dlo)));
                        double ce = d4::pymax(0.0, arb_lower_float(theta_arb * neg_de * arb_from_fr(ehi - elo)));
                        double cu = d4::pymax(0.0, arb_lower_float(theta_arb * pos_du * arb_from_fr(u_clip - ulo)));
                        double sub_err = (16.0 * std::ldexp(1.0, -53)) * (maxabs(Bc) + cd + ce + cu) + 1e-300;
                        double mxv = -INF;
                        bool f2 = true;
                        for (int i = 0; i <= r; i++)
                            for (int j = 0; j <= r; j++)
                                for (int l = 0; l <= D; l++) {
                                    double sub = (cd * ld[(size_t)i] + ce * le[(size_t)j]) + cu * lu[(size_t)l];
                                    double v = Bc(i, j, l) - sub;
                                    if (f2 || v > mxv) mxv = v;
                                    f2 = false;
                                }
                        double adj_ub = nxt(mxv + cerr + sub_err);
                        if (adj_ub <= pi_lo) {
                            info.closed++;
                            info.grad_closed++;
                            double diff_m = adj_ub - pi_lo;
                            if (diff_m > info.worst_margin) info.worst_margin = diff_m;
                            continue;
                        }
                    }
                }
            }
        }

        if (e.depth >= max_depth)
            fail("pair B&B hit max_depth=" + std::to_string(max_depth) + " on d=[" + f_fixed(dlo.to_double(), 6) + "," +
                 f_fixed(dhi.to_double(), 6) + "], e=[" + f_fixed(elo.to_double(), 6) + "," + f_fixed(ehi.to_double(), 6) +
                 "], u>=" + f_fixed(ulo.to_double(), 6) + ", kub=" + f_exp(kub, 6) + ", pf=" + f_exp(pf, 6));

        double w0 = panels ? ((p1hi - p1lo) / (dmax - Q(2))).to_double() / std::ldexp(1.0, e.n1) : 1.0 / std::ldexp(1.0, e.n1);
        double w1 = panels ? ((p2hi - p2lo) / (dmax - Q(2))).to_double() / std::ldexp(1.0, e.n2) : 1.0 / std::ldexp(1.0, e.n2);
        double w2 = u_scale / std::ldexp(1.0, e.n3);
        int ax = (w0 >= w1 && w0 >= w2) ? 0 : ((w1 >= w2) ? 1 : 2);

        // Update rigorous per-box rounding error for splitting along axis ax of degree deg
        double babs = maxabs(B);
        int deg = axis_deg[ax];
        double step_err = deg * u53 * (babs + err) * 1.02 + 1e-300;
        double new_err = nxt(err + step_err);

        auto parts = split_bernstein_3d(B, ax);
        PairEntry L{e.i1, e.i2, e.i3, e.n1, e.n2, e.n3, parts.first, new_err, e.depth + 1};
        PairEntry Rr{e.i1, e.i2, e.i3, e.n1, e.n2, e.n3, parts.second, new_err, e.depth + 1};
        if (ax == 0) {
            Rr.i1 = 2 * e.i1 + 1; Rr.n1 = e.n1 + 1; L.i1 = 2 * e.i1; L.n1 = e.n1 + 1;
        } else if (ax == 1) {
            Rr.i2 = 2 * e.i2 + 1; Rr.n2 = e.n2 + 1; L.i2 = 2 * e.i2; L.n2 = e.n2 + 1;
        } else {
            Rr.i3 = 2 * e.i3 + 1; Rr.n3 = e.n3 + 1; L.i3 = 2 * e.i3; L.n3 = e.n3 + 1;
        }
        stack.push_back(std::move(Rr));
        stack.push_back(std::move(L));
    }
    info.seconds = round2(util::now() - t0);
    return info;
}

// ---------------------------------------------------------------------------
// Exact rational + 200-bit Arb 1D interval verification
// ---------------------------------------------------------------------------
Poly build_diag_poly_in_d(const std::vector<Matrix>& A, const std::vector<Q>& z, int D, int r, const Q& dmax) {
    // x(d) = (2*d - (2 + dmax)) / (dmax - 2) = alpha + beta * d
    Q alpha = -(Q(2) + dmax) / (dmax - Q(2));
    Q beta = Q(2) / (dmax - Q(2));
    std::vector<Poly> Td = cheb_T_series(alpha, beta, r);

    // Asum = sum_{k=0}^D A[k] (since G_k(1) = 1 for all k)
    Matrix Asum((size_t)r + 1, std::vector<Q>((size_t)r + 1));
    for (int i = 0; i <= r; i++)
        for (int j = 0; j <= r; j++) {
            Q s(0);
            for (int k = 0; k <= D; k++) s += A[(size_t)k][(size_t)i][(size_t)j];
            Asum[(size_t)i][(size_t)j] = s;
        }

    Poly g{Q(0)};
    for (int i = 0; i <= r; i++)
        for (int j = 0; j <= r; j++) {
            const Q& c = Asum[(size_t)i][(size_t)j];
            if (!c.is_zero()) g = poly_add(g, poly_mul(Td[(size_t)i], Td[(size_t)j]), Q(1), c / Q(2));
        }
    for (int i = 0; i <= r; i++)
        if (!z[(size_t)i].is_zero()) g = poly_add(g, Td[(size_t)i], Q(1), -z[(size_t)i]);
    return g;
}

Interval1D verify_1d_bound(const Poly& g_poly, const Q& alpha_S, const Q& lo, const Q& hi, const Q& bound,
                           long max_intervals, int max_depth) {
    if (alpha_S < Q(0)) fail("1D check requires alpha_S >= 0 (got " + alpha_S.str() + ")");
    if (!(Q(2) <= lo && lo < hi)) fail("invalid 1D interval [" + lo.str() + ", " + hi.str() + "]");

    Arb alpha_arb = arb_from_fr(alpha_S);
    Arb bound_arb = arb_from_fr(bound);

    struct Item { Q a, b; int depth; };
    std::vector<Item> stack{{lo, hi, 0}};
    long checked = 0;
    double worst_gap = INF;  // bound - upper_bound >= 0

    while (!stack.empty()) {
        if (checked > max_intervals)
            fail("1D check exceeded max_intervals=" + std::to_string(max_intervals) + " on [" +
                 py::float_repr(lo.to_double()) + ", " + py::float_repr(hi.to_double()) + "]");
        Item it = std::move(stack.back());
        stack.pop_back();
        std::vector<Q> bc = poly_reparam_bernstein(g_poly, it.a, it.b);
        Q g_max = q_max(bc);
        // Since S is strictly decreasing and alpha_S >= 0, S(d) <= S(a) on [a, b]
        Arb lhs = alpha_arb * S_arb(it.a) + arb_from_fr(g_max);
        if (lhs <= bound_arb) {
            checked++;
            double gap = arb_lower_float(bound_arb - lhs);
            if (gap < worst_gap) worst_gap = gap;
            continue;
        }
        if (it.depth >= max_depth)
            fail("1D check hit max_depth=" + std::to_string(max_depth) + " on [" + f_fixed(it.a.to_double(), 8) + ", " +
                 f_fixed(it.b.to_double(), 8) + "]: lhs=" + lhs.str() + ", bound=" + f_fixed(bound.to_double(), 10));
        Q mid = (it.a + it.b) / Q(2);
        stack.push_back({mid, it.b, it.depth + 1});
        stack.push_back({it.a, mid, it.depth + 1});
    }
    return {checked, worst_gap};
}

// ---------------------------------------------------------------------------
// Main certificate verification driver
// ---------------------------------------------------------------------------
namespace {

bool int_in(const js::Value& v, long lo, long hi, long& out) {
    if (!v.is_int()) return false;
    try {
        out = (long)v.as_i64();
    } catch (const py::OverflowError&) {
        return false;
    }
    return lo <= out && out <= hi;
}

// The key is a std::string_view, not a const std::string&: GCC 13 and newer warn (-Wdangling-reference) about a reference result
// next to a string-literal argument, although the result never refers to the key.
const js::Value& get_or_null(const js::Value& obj, std::string_view key) {
    static const js::Value null_value;
    const js::Value* v = obj.get(std::string(key));
    return v ? *v : null_value;
}

struct BoundSpec {
    Q lo, hi;
    std::string alpha;
    Q m;
};

struct IntervalKey {
    Q lo, hi;
    std::string alpha;
    bool operator<(const IntervalKey& o) const {
        if (lo != o.lo) return lo < o.lo;
        if (hi != o.hi) return hi < o.hi;
        return alpha < o.alpha;
    }
};

}  // namespace

js::Value verify_certificate(const std::string& cert_path, const std::string* out_path) {
    double t0 = util::now();
    std::string payload = util::read_file(cert_path);
    js::Value data;
    try {
        data = d4::strict_json_loads_bytes(payload);
    } catch (const py::ValueError& exc) {
        fail(std::string("invalid certificate JSON: ") + exc.what());
    }
    if (!data.is_object()) fail("certificate is not an object");

    long D = 0, r = 0;
    {
        const js::Value& vD = get_or_null(data, "D");
        const js::Value& vr = get_or_null(data, "r");
        if (!int_in(vD, 0, 40, D)) fail("D must be an int in [0, 40]");
        if (!int_in(vr, 0, 40, r)) fail("r must be an int in [0, 40]");
    }

    Q dmax = d4::parse_exact_rational(get_or_null(data, "dmax"), "dmax");
    if (dmax <= Q(2)) fail("dmax must exceed 2 (got " + dmax.str() + ")");
    if (dmax * dmax >= Q(8)) fail("dmax^2 must be < 8 so tau(d, d') is increasing in both radii (got dmax=" + dmax.str() + ")");

    Q theta;
    {
        js::Value default_theta = js::Value::str("1");
        const js::Value* tv = data.get("theta");
        theta = d4::parse_exact_rational(tv ? *tv : default_theta, "theta");
    }
    if (!(Q(0) < theta && theta <= Q(1))) fail("theta must be in (0, 1] (got " + theta.str() + ")");

    const js::Value& A_raw = get_or_null(data, "A");
    if (!A_raw.is_array() || (long)A_raw.size() != D + 1) fail("A must be a list of length D+1=" + std::to_string(D + 1));
    std::vector<Matrix> A;
    for (size_t k = 0; k < A_raw.arr.size(); k++) {
        const js::Value& mat = A_raw.arr[k];
        if (!mat.is_array() || (long)mat.size() != r + 1) fail("A[" + std::to_string(k) + "] must have " + std::to_string(r + 1) + " rows");
        Matrix parsed;
        for (size_t i = 0; i < mat.arr.size(); i++) {
            const js::Value& row = mat.arr[i];
            if (!row.is_array() || (long)row.size() != r + 1)
                fail("A[" + std::to_string(k) + "][" + std::to_string(i) + "] must have " + std::to_string(r + 1) + " entries");
            std::vector<Q> prow;
            for (size_t j = 0; j < row.arr.size(); j++)
                prow.push_back(d4::parse_exact_rational(row.arr[j], "A[" + std::to_string(k) + "][" + std::to_string(i) + "][" + std::to_string(j) + "]"));
            parsed.push_back(prow);
        }
        for (long i = 0; i <= r; i++)
            for (long j = i + 1; j <= r; j++)
                if (parsed[(size_t)i][(size_t)j] != parsed[(size_t)j][(size_t)i])
                    fail("A[" + std::to_string(k) + "] is not symmetric at (" + std::to_string(i) + "," + std::to_string(j) + ")");
        A.push_back(parsed);
    }

    const js::Value& z_raw = get_or_null(data, "z");
    if (!z_raw.is_array() || (long)z_raw.size() != r + 1) fail("z must have length " + std::to_string(r + 1));
    std::vector<Q> z;
    for (size_t i = 0; i < z_raw.arr.size(); i++) z.push_back(d4::parse_exact_rational(z_raw.arr[i], "z[" + std::to_string(i) + "]"));
    Q t_val = d4::parse_exact_rational(get_or_null(data, "t"), "t");

    const js::Value& bounds_raw = get_or_null(data, "bounds");
    if (!bounds_raw.is_array() || bounds_raw.arr.empty()) fail("bounds must be a nonempty list");
    std::vector<BoundSpec> bounds;
    std::set<IntervalKey> intervals;
    for (size_t idx = 0; idx < bounds_raw.arr.size(); idx++) {
        const js::Value& b = bounds_raw.arr[idx];
        std::string tag = "bounds[" + std::to_string(idx) + "]";
        if (!b.is_object()) fail(tag + " is not an object");
        Q lo = d4::parse_exact_rational(get_or_null(b, "lo"), tag + ".lo");
        Q hi = d4::parse_exact_rational(get_or_null(b, "hi"), tag + ".hi");
        Q mv = d4::parse_exact_rational(get_or_null(b, "m"), tag + ".m");
        const js::Value& alpha_v = get_or_null(b, "alpha");
        if (!(alpha_v.is_str() && (alpha_v.s == "1" || alpha_v.s == "theta"))) fail(tag + ".alpha must be \"1\" or \"theta\"");
        const std::string alpha = alpha_v.s;
        if (!(Q(2) <= lo && lo < hi && hi <= dmax))
            fail(tag + " interval [" + lo.str() + ", " + hi.str() + "] out of [2, " + dmax.str() + "]");
        IntervalKey key{lo, hi, alpha};
        if (intervals.count(key)) fail(tag + ": duplicate radial interval and alpha");
        intervals.insert(key);
        bounds.push_back(BoundSpec{lo, hi, alpha, mv});
    }

    // 1. Exact rational LDL^T PSD checks
    for (long k = 1; k <= D; k++) {
        auto ok = ldl_psd_exact(A[(size_t)k]);
        if (!ok.first) fail("A[" + std::to_string(k) + "] failed exact rational LDL^T PSD check");
    }
    Matrix M0;
    for (size_t i = 0; i < A[0].size(); i++) {
        std::vector<Q> row = A[0][i];
        row.push_back(z[i]);
        M0.push_back(row);
    }
    {
        std::vector<Q> last = z;
        last.push_back(t_val);
        M0.push_back(last);
    }
    auto psd0 = ldl_psd_exact(M0);
    if (!psd0.first) fail("[[A[0], z], [z^T, t]] failed exact rational LDL^T PSD check");
    {
        std::string line = "[PASS] exact rational LDL^T PSD checks (D=" + std::to_string(D) + ", r=" + std::to_string(r) + ", t=" + f_fixed(t_val.to_double(), 10) +
                           ", last_piv=" + f_exp(psd0.second.back().to_double(), 3) + ")";
        std::cout << line << std::endl;
    }

    // 2. 3D pair inequality K(d, d', u) <= theta * Pi(d/2, d'/2, u)
    PairInfo pair_info = verify_pair_inequality(A, (int)D, (int)r, dmax, theta);
    {
        std::string line = "[PASS] pair inequality K <= theta*Pi: closed=" + std::to_string(pair_info.closed) + ", dropped=" + std::to_string(pair_info.dropped) +
                           ", arb=" + std::to_string(pair_info.arb_calls) + ", worst=" + f_exp(pair_info.worst_margin, 3) + " [" +
                           py::float_repr(pair_info.seconds) + "s]";
        std::cout << line << std::endl;
    }

    // 3. Radial bounds alpha * S(d) + g(d) <= m
    Poly g_poly = build_diag_poly_in_d(A, z, (int)D, (int)r, dmax);
    js::Value bounds_out = js::Value::array();
    for (const BoundSpec& bs : bounds) {
        Interval1D info = verify_1d_bound(g_poly, bs.alpha == "theta" ? theta : Q(1), bs.lo, bs.hi, bs.m);
        js::Value o = js::Value::object();
        o.set("lo", js::Value::str(bs.lo.str()));
        o.set("hi", js::Value::str(bs.hi.str()));
        o.set("alpha", js::Value::str(bs.alpha));
        o.set("m", js::Value::str(bs.m.str()));
        o.set("intervals", js::Value::integer(info.intervals));
        o.set("least_room", js::Value::real(info.least_room));
        bounds_out.push(o);
    }
    std::cout << "[PASS] " << bounds.size() << " radial bounds" << std::endl;

    js::Value pair_json = js::Value::object();
    pair_json.set("closed", js::Value::integer(pair_info.closed));
    pair_json.set("grad_closed", js::Value::integer(pair_info.grad_closed));
    pair_json.set("dropped", js::Value::integer(pair_info.dropped));
    pair_json.set("arb_calls", js::Value::integer(pair_info.arb_calls));
    pair_json.set("worst_margin", js::Value::real(pair_info.worst_margin));
    pair_json.set("seconds", js::Value::real(pair_info.seconds));

    double total_seconds = round2(util::now() - t0);
    js::Value receipt = js::Value::object();
    receipt.set("status", js::Value::str("PASS"));
    receipt.set("cert", js::Value::str(cert_path));
    receipt.set("cert_sha256", js::Value::str(util::sha256_hex(payload)));
    receipt.set("D", js::Value::integer(D));
    receipt.set("r", js::Value::integer(r));
    receipt.set("dmax", js::Value::str(dmax.str()));
    receipt.set("theta", js::Value::str(theta.str()));
    receipt.set("t", js::Value::str(t_val.str()));
    receipt.set("bounds", bounds_out);
    receipt.set("pair_check", pair_json);
    receipt.set("total_seconds", js::Value::real(total_seconds));
    {
        std::string line = "PASS: kernel and " + std::to_string(bounds.size()) + " radial bounds hold (theta = " + theta.str() +
                           ", dmax = " + f_fixed(dmax.to_double(), 7) + ") [" + py::float_repr(total_seconds) + "s]";
        std::cout << line << std::endl;
    }
    if (out_path) {
        js::DumpOptions opt;
        opt.indent = 2;
        util::write_file(*out_path, js::dump(receipt, opt));
    }
    return receipt;
}

int main_verify_order_stat(int argc, char** argv) {
    if (argc < 2 || argc > 3) {
        std::cerr << "Usage: verify_order_stat CERT.json [OUT_RECEIPT.json]" << std::endl;
        return 2;
    }
    std::string out;
    if (argc == 3) out = argv[2];
    verify_certificate(argv[1], argc == 3 ? &out : nullptr);
    return 0;
}

}  // namespace d4::os
