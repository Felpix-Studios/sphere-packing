// C++ port of verify/D6/verify_d6_bonferroni.py; see d6.hpp.
#include "d6.hpp"

#include <flint/arb.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <cfloat>
#include <cmath>
#include <cstdio>
#include <deque>
#include <iostream>
#include <limits>
#include <map>
#include <queue>
#include <string_view>

#include "../common/polylemma.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/quadratic.hpp"
#include "../common/util.hpp"
#include "source_hashes.hpp"

namespace d6 {

using py::ArithmeticError;
using py::OverflowError;
using py::ValueError;
constexpr double INF = std::numeric_limits<double>::infinity();

const char* VERIFIER_VERSION = "d6-certification-v4";
static inline double pymin(double a, double b) { return b < a ? b : a; }  // Python min(a, b)
static inline double pymax(double a, double b) { return b > a ? b : a; }  // Python max(a, b)
static inline Q qmax(const Q& a, const Q& b) { return b > a ? b : a; }
static inline Q qmin(const Q& a, const Q& b) { return b < a ? b : a; }

// Fraction formatted with :.6f (Python 3.12+ Fraction.__format__: exact, half to even).
static std::string fmt_q6(const Q& q) {
    fmpz_t n, d, scaled, r;
    fmpz_init(n); fmpz_init(d); fmpz_init(scaled); fmpz_init(r);
    fmpz_abs(n, fmpq_numref(q.v));
    fmpz_set(d, fmpq_denref(q.v));
    fmpz_mul_ui(n, n, 1000000);
    fmpz_fdiv_qr(scaled, r, n, d);
    fmpz_mul_2exp(r, r, 1);
    int c = fmpz_cmp(r, d);
    if (c > 0 || (c == 0 && fmpz_is_odd(scaled))) fmpz_add_ui(scaled, scaled, 1);
    char* s = fmpz_get_str(nullptr, 10, scaled);
    std::string digits(s);
    flint_free(s);
    while (digits.size() < 7) digits = "0" + digits;
    std::string out = digits.substr(0, digits.size() - 6) + "." + digits.substr(digits.size() - 6);
    if (q.sign() < 0) out = "-" + out;
    fmpz_clear(n); fmpz_clear(d); fmpz_clear(scaled); fmpz_clear(r);
    return out;
}

// ---------- Runtime binary64 environment ----------

void check_binary64_environment() {
    // sys.float_info: radix, mant_dig, max_exp, min_exp, rounds
    if (!(std::numeric_limits<double>::radix == 2 && std::numeric_limits<double>::digits == 53 && std::numeric_limits<double>::max_exponent == 1024 &&
          std::numeric_limits<double>::min_exponent == -1021 && std::numeric_limits<double>::round_style == std::round_to_nearest))
        throw ValueError("requires round-to-nearest binary64");
    volatile double tiny = DBL_MIN;
    volatile double half = 0.5;
    double product = tiny * half;
    if (!(0.0 < product && product < tiny)) throw ValueError("requires gradual underflow in binary64 arithmetic");
    check_runtime_binary64_arrays();
}

void init_module() {
    py::ctx.set_dps(65);
    check_binary64_environment();
}

// ---------- Strict Parsing & Exact Rational Utilities ----------

static std::string type_name(const js::Value& v) {
    switch (v.k) {
        case js::Kind::Null: return "NoneType";
        case js::Kind::Bool: return "bool";
        case js::Kind::Int: return "int";
        case js::Kind::Float: return "float";
        case js::Kind::Str: return "str";
        case js::Kind::Array: return "list";
        case js::Kind::Object: return "dict";
    }
    return "object";
}

long parse_pos_int(const js::Value& val, const std::string& name, bool allow_zero) {
    if (val.is_bool() || !val.is_int()) throw ValueError(name + ": expected integer, got " + type_name(val));
    bool negative = !val.num.empty() && val.num[0] == '-';
    bool zero = val.num == "0" || val.num == "-0";
    if (allow_zero) {
        if (negative && !zero) throw ValueError(name + ": expected >= 0, got " + val.num);
    } else {
        if (negative || zero) throw ValueError(name + ": expected > 0, got " + val.num);
    }
    if (val.num.size() > 18) return std::numeric_limits<long>::max() / 4;
    return zero ? 0L : std::stol(val.num);
}

double arb_upper_f64(const Arb& x) {
    Arb target = x.upper();
    double candidate = target.to_double();
    if (!std::isfinite(candidate)) return INF;
    while (Arb::from_double(candidate) < target) candidate = py::nextafter(candidate, INF);
    while (true) {
        double previous = py::nextafter(candidate, -INF);
        if (!std::isfinite(previous) || Arb::from_double(previous) < target) return candidate;
        candidate = previous;
    }
}

double arb_lower_f64(const Arb& x) {
    Arb target = x.lower();
    double candidate = target.to_double();
    if (!std::isfinite(candidate)) return -INF;
    while (Arb::from_double(candidate) > target) candidate = py::nextafter(candidate, -INF);
    while (true) {
        double successor = py::nextafter(candidate, INF);
        if (!std::isfinite(successor) || Arb::from_double(successor) > target) return candidate;
        candidate = successor;
    }
}

// Fraction.from_float(c) < v and > v: from_float raises for nonfinite c.
static void check_from_float(double c) {
    if (std::isnan(c)) throw ValueError("cannot convert NaN to integer ratio");
    if (std::isinf(c)) throw OverflowError("cannot convert Infinity to integer ratio");
}
static bool from_float_lt(double c, const Q& v) { check_from_float(c); return py::gt(v, c); }
static bool from_float_gt(double c, const Q& v) { check_from_float(c); return py::lt(v, c); }

double fraction_upper_f64(const Q& value) {
    double candidate = value.to_double();
    if (!std::isfinite(candidate)) return INF;
    while (from_float_lt(candidate, value)) candidate = py::nextafter(candidate, INF);
    while (true) {
        double previous = py::nextafter(candidate, -INF);
        if (!std::isfinite(previous) || from_float_lt(previous, value)) return candidate;
        candidate = previous;
    }
}

double fraction_lower_f64(const Q& value) {
    double candidate = value.to_double();
    if (!std::isfinite(candidate)) return -INF;
    while (from_float_gt(candidate, value)) candidate = py::nextafter(candidate, -INF);
    while (true) {
        double successor = py::nextafter(candidate, INF);
        if (!std::isfinite(successor) || from_float_gt(successor, value)) return candidate;
        candidate = successor;
    }
}

static double nextafter_n(double value, double direction, int count = 8) {
    if (!std::isfinite(value)) return value;
    for (int i = 0; i < count; i++) value = py::nextafter(value, direction);
    return value;
}

double outward_sum(const std::vector<double>& values) {
    double total = py::fsum(values);
    if (!std::isfinite(total)) return total;
    return nextafter_n(total, INF);
}
double outward_sum(std::initializer_list<double> values) { return outward_sum(std::vector<double>(values)); }

double bounded_scale(const std::vector<double>& values) {
    for (double v : values)
        if (!(std::isfinite(v) && std::fabs(v) <= MAX_COEFFICIENT_SCALE)) throw ValueError("nonfinite or out-of-range binary64 coefficient arithmetic");
    double m = MIN_ROUNDOFF_SCALE;
    for (double v : values) m = pymax(m, std::fabs(v));
    return m;
}
double bounded_scale(std::initializer_list<double> values) { return bounded_scale(std::vector<double>(values)); }

// np.min and np.max: a NaN anywhere gives NaN.
static void tensor_min_max(const T3& values, double& mn, double& mx) {
    mn = values.a[0];
    mx = values.a[0];
    bool nan = false;
    for (double x : values.a) {
        if (std::isnan(x)) nan = true;
        if (x < mn) mn = x;
        if (x > mx) mx = x;
    }
    if (nan) mn = mx = std::numeric_limits<double>::quiet_NaN();
}

double coefficient_scale(const T3& values, double error) {
    require_runtime_rounding();
    if (values.a.empty()) throw ValueError("unsupported binary64 Bernstein tensor degree or dtype");
    for (int k = 0; k < 3; k++)
        if (!(1 <= values.n[k] && values.n[k] <= MAX_BERNSTEIN_DEGREE + 1)) throw ValueError("unsupported binary64 Bernstein tensor degree or dtype");
    if (!(0.0 <= error && error <= MAX_COEFFICIENT_SCALE)) throw ValueError("invalid Bernstein coefficient error");
    double mn, mx;
    tensor_min_max(values, mn, mx);
    double largest = bounded_scale({mn, mx});
    double scale = outward_sum({largest, error});
    bounded_scale({scale});
    return scale;
}

double outward_max_plus_error(const T3& values, double err) {
    coefficient_scale(values, err);
    double mn, mx;
    tensor_min_max(values, mn, mx);
    return outward_sum({mx, err});
}

// D6's arb_box: the midpoint of the endpoints joined with both of them, in that order.
Arb arb_box(double lo, double hi) {
    Arb a_lo = Arb::from_double(lo);
    Arb a_hi = Arb::from_double(hi);
    Arb mid = (a_lo + a_hi) / 2L;
    return mid.union_(a_lo).union_(a_hi);
}

// ---------- Exact Rational Polynomials ----------

std::vector<Poly> gegenbauer_6d_rat(long D) {
    Q lam(2L, 1L);
    std::vector<Poly> C{Poly{Q(1L)}};
    if (D >= 1) C.push_back(Poly{Q(0L), Q(2L) * lam});
    for (long k = 2; k <= D; k++) {
        Poly t1 = poly_mul(Poly{Q(0L), Q(2L, k) * (Q(k) + lam - Q(1L))}, C[k - 1]);
        Poly t2 = poly_scale(C[k - 2], -((Q(k) + Q(2L) * lam - Q(2L)) / Q(k)));
        C.push_back(poly_add(t1, t2));
    }
    std::vector<Poly> P;
    for (long k = 0; k <= D; k++) {
        Q norm((k + 1) * (k + 2) * (k + 3), 6);
        P.push_back(poly_scale(C[k], Q(1L, 1L) / norm));
    }
    return P;
}

using Key3 = std::array<long, 3>;
using Dict3 = std::map<Key3, Q>;  // exact values: summation order does not change results

static Dict3 drop_zeros(const Dict3& in) {
    Dict3 out;
    for (const auto& [k, v] : in)
        if (!v.is_zero()) out.emplace(k, v);
    return out;
}

static Dict3 mul_3d(const Dict3& A, const Dict3& B) {
    Dict3 out;
    for (const auto& [ka, va] : A) {
        if (va.is_zero()) continue;
        for (const auto& [kb, vb] : B) {
            if (vb.is_zero()) continue;
            Key3 key = {ka[0] + kb[0], ka[1] + kb[1], ka[2] + kb[2]};
            auto it = out.find(key);
            if (it == out.end()) out.emplace(key, va * vb);
            else it->second += va * vb;
        }
    }
    return drop_zeros(out);
}

static Dict3 add_3d(const Dict3& A, const Dict3& B, const Q& scale_A, const Q& scale_B) {
    Dict3 out;
    for (const auto& [kk, vv] : A) out.emplace(kk, scale_A * vv);
    for (const auto& [kk, vv] : B) {
        auto it = out.find(kk);
        if (it == out.end()) out.emplace(kk, Q(0L) + scale_B * vv);
        else it->second += scale_B * vv;
    }
    return drop_zeros(out);
}

// Q_k^(6)(u, v, t): Q_0 = 1, Q_1 = t - uv,
//   Q_j = ((2j+1)/(j+2)) (t - uv) Q_{j-1} - ((j-1)/(j+2)) (1-u^2)(1-v^2) Q_{j-2}.
static Dict3 build_Q_k_3d_6d_rat(long k) {
    if (k == 0) return Dict3{{{0, 0, 0}, Q(1L)}};
    Dict3 z_poly{{{0, 0, 1}, Q(1L)}, {{1, 1, 0}, Q(-1L)}};
    Dict3 s_poly{{{0, 0, 0}, Q(1L)}, {{2, 0, 0}, Q(-1L)}, {{0, 2, 0}, Q(-1L)}, {{2, 2, 0}, Q(1L)}};
    Dict3 Q0{{{0, 0, 0}, Q(1L)}};
    Dict3 Q1 = z_poly;
    if (k == 1) return Q1;
    for (long j = 2; j <= k; j++) {
        Q c1(2 * j + 1, j + 2);
        Q c2 = -Q(j - 1, j + 2);
        Dict3 Q2 = add_3d(mul_3d(z_poly, Q1), mul_3d(s_poly, Q0), c1, c2);
        Q0 = Q1;
        Q1 = Q2;
    }
    return Q1;
}

QT3 build_RB_monomial_3d(const Block& blk, long deg) {
    std::vector<Poly> L = legendre_polys_rat(deg);
    Dict3 Y;
    for (long k = 0; k <= deg; k++) {
        const Matrix& Fk = blk[k];
        long mk = deg + 1 - k;
        std::vector<std::vector<Q>> Wk(mk, std::vector<Q>(mk, Q(0L)));
        for (long i = 0; i < mk; i++) {
            const Poly& Li = L[i];
            for (long j = 0; j < mk; j++) {
                const Q& fij = Fk[i][j];
                if (fij.is_zero()) continue;
                const Poly& Lj = L[j];
                for (size_t a = 0; a < Li.size(); a++) {
                    if (Li[a].is_zero()) continue;
                    for (size_t b = 0; b < Lj.size(); b++)
                        if (!Lj[b].is_zero()) Wk[a][b] += fij * Li[a] * Lj[b];
                }
            }
        }
        Dict3 Qk = build_Q_k_3d_6d_rat(k);
        for (const auto& [kk, qval] : Qk)
            for (long a = 0; a < mk; a++)
                for (long b = 0; b < mk; b++) {
                    const Q& wab = Wk[a][b];
                    if (!wab.is_zero()) {
                        Key3 key = {a + kk[0], b + kk[1], kk[2]};
                        auto it = Y.find(key);
                        if (it == Y.end()) Y.emplace(key, wab * qval);
                        else it->second += wab * qval;
                    }
                }
    }
    QT3 C(deg + 1, deg + 1, deg + 1);
    const int perms[6][3] = {{0, 1, 2}, {1, 0, 2}, {0, 2, 1}, {2, 0, 1}, {1, 2, 0}, {2, 1, 0}};
    for (const auto& [e, val] : Y) {
        if (val.is_zero()) continue;
        py::require(e[0] <= deg && e[1] <= deg && e[2] <= deg,
                    "Unexpected degree (" + std::to_string(e[0]) + ", " + std::to_string(e[1]) + ", " + std::to_string(e[2]) + ") > " + std::to_string(deg));
        Q v6 = val / Q(6L);
        for (const auto& p : perms) C(e[p[0]], e[p[1]], e[p[2]]) += v6;
    }
    return C;
}

// ---------- Exact Monomial -> Bernstein Conversion & Outward-Rounded de Casteljau ----------

std::pair<T3, double> tensor3_monomial_to_bernstein_f64_with_err(const QT3& C, const Arb& a_lo0, const Arb& a_hi0, const Arb& a_lo1,
                                                                  const Arb& a_hi1, const Arb& a_lo2, const Arb& a_hi2) {
    int d0 = C.n[0] - 1, d1 = C.n[1] - 1, d2 = C.n[2] - 1;
    if (std::max({d0, d1, d2}) > MAX_BERNSTEIN_DEGREE) throw ValueError("unsupported Bernstein tensor degree");
    auto M0 = power_to_bernstein_matrix_arb(d0, a_lo0, a_hi0);
    auto M1 = power_to_bernstein_matrix_arb(d1, a_lo1, a_hi1);
    auto M2 = power_to_bernstein_matrix_arb(d2, a_lo2, a_hi2);
    auto idx = [&](int i, int j, int k) { return ((size_t)i * (d1 + 1) + j) * (d2 + 1) + k; };
    std::vector<Arb> T2((size_t)(d0 + 1) * (d1 + 1) * (d2 + 1), Arb(0L));
    for (int i = 0; i <= d0; i++)
        for (int j = 0; j <= d1; j++) {
            std::vector<Arb> row;
            for (int k = 0; k <= d2; k++) row.push_back(frac_to_arb(C(i, j, k)));
            for (int b2 = 0; b2 <= d2; b2++) {
                Arb s(0L);
                for (int k = 0; k <= d2; k++)
                    if (!C(i, j, k).is_zero()) s = s + M2[b2][k] * row[k];
                T2[idx(i, j, b2)] = s;
            }
        }
    std::vector<Arb> T1(T2.size(), Arb(0L));
    for (int i = 0; i <= d0; i++)
        for (int b1 = 0; b1 <= d1; b1++)
            for (int b2 = 0; b2 <= d2; b2++) {
                Arb s(0L);
                for (int j = 0; j <= d1; j++) s = s + M1[b1][j] * T2[idx(i, j, b2)];
                T1[idx(i, b1, b2)] = s;
            }
    T3 B(d0 + 1, d1 + 1, d2 + 1);
    double max_err = 0.0;
    for (int b0 = 0; b0 <= d0; b0++)
        for (int b1 = 0; b1 <= d1; b1++)
            for (int b2 = 0; b2 <= d2; b2++) {
                Arb s(0L);
                for (int i = 0; i <= d0; i++) s = s + M0[b0][i] * T1[idx(i, b1, b2)];
                double fval = s.mid().to_double();
                bounded_scale({fval});
                B(b0, b1, b2) = fval;
                Arb diff = abs(s - Arb::from_double(fval));
                double e = arb_upper_f64(diff);
                bounded_scale({e});
                if (e > max_err) max_err = e;
            }
    coefficient_scale(B, max_err);
    return {B, max_err};
}

static T3 flip(const T3& B, int axis) {
    T3 out = B;
    for (int i = 0; i < B.n[0]; i++)
        for (int j = 0; j < B.n[1]; j++)
            for (int k = 0; k < B.n[2]; k++) {
                int idx[3] = {i, j, k};
                idx[axis] = B.n[axis] - 1 - idx[axis];
                out(i, j, k) = B(idx[0], idx[1], idx[2]);
            }
    return out;
}

Split split_bernstein_axis_f64(const T3& B, double err, int axis) {
    double max_abs = coefficient_scale(B, err);
    int d = B.n[axis] - 1;
    if (d == 0) return Split{B, B, err};
    T3 left = B, right = B;
    size_t st = B.stride(axis);
    std::vector<double> work(d + 1);
    for (size_t f : B.fibers(axis)) {
        for (int i = 0; i <= d; i++) work[i] = B.a[f + i * st];
        left.a[f] = work[0];
        right.a[f + d * st] = work[d];
        for (int r = 1; r <= d; r++) {
            for (int i = 0; i <= d - r; i++) work[i] = 0.5 * (work[i] + work[i + 1]);
            left.a[f + r * st] = work[0];
            right.a[f + (d - r) * st] = work[d - r];
        }
    }
    double step_err = outward_sum({(4.0 * d) * EPSILON * max_abs});
    double err_new = outward_sum({err, step_err});
    coefficient_scale(left, err_new);
    coefficient_scale(right, err_new);
    return Split{std::move(left), std::move(right), err_new};
}

std::pair<T3, double> clip_bernstein_right_f64(const T3& B, double err, int axis, double t) {
    if (!(0.0 <= t && t <= 1.0)) throw ValueError("invalid retained Bernstein clip length");
    double max_abs = coefficient_scale(B, err);
    if (t == 1.0) return {B, err};
    int d = B.n[axis] - 1;
    if (d == 0) return {B, err};
    T3 out = B;
    size_t st = B.stride(axis);
    double omt = 1.0 - t;
    std::vector<double> work(d + 1);
    for (size_t f : B.fibers(axis)) {
        for (int i = 0; i <= d; i++) work[i] = B.a[f + i * st];
        out.a[f] = work[0];
        for (int r = 1; r <= d; r++) {
            for (int i = 0; i <= d - r; i++) work[i] = omt * work[i] + t * work[i + 1];
            out.a[f + r * st] = work[0];
        }
    }
    double step_err = outward_sum({(8.0 * d) * EPSILON * max_abs});
    double err_new = outward_sum({err, step_err});
    coefficient_scale(out, err_new);
    return {std::move(out), err_new};
}

std::pair<T3, double> clip_bernstein_left_by_len_f64(const T3& B, double err, int axis, double len_clip) {
    auto [clip, err_new] = clip_bernstein_right_f64(flip(B, axis), err, axis, len_clip);
    return {flip(clip, axis), err_new};
}

// ---------- Exact 200-Bit Arb D6 Geometry ----------

static Arb tan_(const Arb& x) { Arb r; arb_tan(r.v, x.v, py::ctx.prec); return r; }
static Arb arb_max_(const Arb& a, const Arb& b) { Arb r; arb_max(r.v, a.v, b.v, py::ctx.prec); return r; }

Arb V6_arb(const Arb& R) {
    Arb pi = Arb::pi();
    return (py::pow(pi, 3L) / Arb(6L)) * py::pow(R, 6L);
}

Arb S6_arb_point(const Arb& d, const Arb& R) {
    Arb h = d / 2L;
    if (h >= R) return Arb(0L);
    Arb r2 = R * R;
    Arb h2 = h * h;
    Arb rem = r2 - h2;
    if (!(rem > Arb(0L))) throw ValueError("Unresolved cap endpoint");
    Arb w = rem.sqrt();
    Arb I = (Arb(5L) / Arb(16L)) * py::pow(r2, 3L) * (h / R).acos() -
            (h * w / Arb(48L)) * (Arb(33L) * r2 * r2 - Arb(26L) * r2 * h2 + Arb(8L) * h2 * h2);
    return (Arb(8L) * py::pow(Arb::pi(), 2L) / Arb(15L)) * I;
}

Arb G6_arb(const Arb& h, const Arb& x, const Arb& R) {
    Arb r2 = R * R;
    Arb h2 = h * h;
    Arb t = tan_(x);
    Arb t2 = t * t;
    Arb t3 = t2 * t;
    Arb t5 = t3 * t2;
    return (py::pow(r2, 3L) * x - Arb(3L) * (r2 * r2) * h2 * t + Arb(3L) * r2 * (h2 * h2) * (t + t3 / Arb(3L)) -
            (h2 * h2 * h2) * (t + Arb(2L) * t3 / Arb(3L) + t5 / Arb(5L)));
}

Arb H6_arb(const Arb& h, const Arb& x, const Arb& R) {
    Arb r2 = R * R;
    Arb h2 = h * h;
    Arb t = tan_(x);
    Arb t2 = t * t;
    Arb t3 = t2 * t;
    Arb t5 = t3 * t2;
    return ((r2 * r2) * t - Arb(2L) * r2 * h2 * (t + t3 / Arb(3L)) + (h2 * h2) * (t + Arb(2L) * t3 / Arb(3L) + t5 / Arb(5L)));
}

Arb Pi6_2_arb_point(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R) {
    Arb h1 = d1 / 2L;
    Arb h2 = d2 / 2L;
    if (h1 >= R || h2 >= R) return Arb(0L);
    if (u <= Arb(-1L)) return Arb(0L);
    if (u >= Arb(1L)) return S6_arb_point(arb_max_(d1, d2), R);
    Arb a1 = (h1 / R).acos();
    Arb a2 = (h2 / R).acos();
    Arb gamma = u.acos();
    if (gamma >= a1 + a2) return Arb(0L);
    if (!(gamma < a1 + a2)) throw ValueError("Unresolved pair tangency");

    bool use_L_a1 = (-a1) >= (gamma - a2);
    bool use_L_a2 = (gamma - a2) >= (-a1);
    bool use_U_a1 = a1 <= (gamma + a2);
    bool use_U_a2 = (gamma + a2) <= a1;
    if (!(use_L_a1 || use_L_a2) || !(use_U_a1 || use_U_a2)) throw ValueError("Ambiguous L/U branch in Pi6_2_arb_point");

    Arb L = use_L_a1 ? -a1 : (gamma - a2);
    Arb U = use_U_a1 ? a1 : (gamma + a2);
    if (L >= U) return Arb(0L);

    Arb sg = gamma.sin();
    Arb pc = Arb::atan2(h2 - h1 * u, h1 * sg);
    Arb pref = py::pow(Arb::pi(), 2L) / Arb(12L);

    if (pc <= L) return pref * (G6_arb(h1, U, R) - G6_arb(h1, L, R));
    if (pc >= U) return pref * (G6_arb(h2, U - gamma, R) - G6_arb(h2, L - gamma, R));
    if (!(L < pc && pc < U)) throw ValueError("Unresolved pair crossing");

    return pref * (G6_arb(h2, pc - gamma, R) - G6_arb(h2, L - gamma, R) + G6_arb(h1, U, R) - G6_arb(h1, pc, R));
}

std::optional<std::array<Arb, 3>> Pi6_2_grad_arb_box(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R) {
    Arb h1 = d1 / 2L;
    Arb h2 = d2 / 2L;
    if (!(h1 < R && h2 < R && u > Arb(-1L) && u < Arb(1L))) return std::nullopt;
    Arb a1 = (h1 / R).acos();
    Arb a2 = (h2 / R).acos();
    Arb gamma = u.acos();
    if (gamma >= a1 + a2) return std::array<Arb, 3>{Arb(0L), Arb(0L), Arb(0L)};
    if (!(gamma < a1 + a2)) return std::nullopt;

    bool L_is_a2 = (gamma - a2) > (-a1);
    bool L_is_a1 = (-a1) > (gamma - a2);
    bool U_is_a1 = a1 < (gamma + a2);
    bool U_is_a2 = (gamma + a2) < a1;
    if (!((L_is_a2 || L_is_a1) && (U_is_a1 || U_is_a2))) return std::nullopt;
    Arb L = L_is_a2 ? (gamma - a2) : (-a1);
    Arb U = U_is_a1 ? a1 : (gamma + a2);
    if (!(L < U)) return std::nullopt;

    Arb sg = gamma.sin();
    Arb pc = Arb::atan2(h2 - h1 * u, h1 * sg);
    if (!(L < pc && pc < U)) return std::nullopt;

    Arb p0_sq = (h1 * h1 + h2 * h2 - Arb(2L) * h1 * h2 * u) / (sg * sg);
    Arb rem = R * R - p0_sq;
    if (!(rem > Arb(0L))) return std::nullopt;

    Arb pi2 = py::pow(Arb::pi(), 2L);
    Arb du = (pi2 / (Arb(12L) * sg)) * py::pow(rem, 3L);
    Arb dd1 = -(pi2 / Arb(4L)) * h1 * (H6_arb(h1, U, R) - H6_arb(h1, pc, R));
    Arb dd2 = -(pi2 / Arb(4L)) * h2 * (H6_arb(h2, pc - gamma, R) - H6_arb(h2, L - gamma, R));
    return std::array<Arb, 3>{dd1, dd2, du};
}

double Pi6_2_lower_corner_f64(double d1_hi, double d2_hi, double u_lo, const Arb& R) {
    try {
        Arb val = Pi6_2_arb_point(Arb::from_double(d1_hi), Arb::from_double(d2_hi), Arb::from_double(u_lo), R);
        return pymax(0.0, arb_lower_f64(val));
    } catch (const ValueError&) {
        return 0.0;
    }
}

double Pi6_2_upper_corner_f64(double d1_lo, double d2_lo, double u_hi, const Arb& R) {
    try {
        Arb val = Pi6_2_arb_point(Arb::from_double(d1_lo), Arb::from_double(d2_lo), Arb::from_double(u_hi), R);
        return pymax(0.0, arb_upper_f64(val));
    } catch (const ValueError&) {
        Arb dm = Arb::from_double(pymax(d1_lo, d2_lo));
        return pymax(0.0, arb_upper_f64(S6_arb_point(dm, R)));
    }
}

// ---------- Condition (D): Exact 200-Bit Arb 1D Verification ----------

js::Value verify_condition_D(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs,
                             const std::vector<Matrix>& As, const std::vector<Q>& z, const std::vector<Q>& c_Bs) {
    long n_blk = (long)shells.size();
    std::vector<Q> anchors{Q(2L)};
    for (const auto& s : shells) anchors.push_back(s);
    anchors.push_back(d_end_basis);
    long r_tot = 0;
    for (long r : rs) r_tot += r;
    std::vector<std::vector<Q>> A_sum(r_tot, std::vector<Q>(r_tot, Q(0L)));
    for (long i = 0; i < r_tot; i++)
        for (long j = 0; j < r_tot; j++)
            for (size_t k = 0; k < As.size(); k++) A_sum[i][j] += As[k][i][j];

    double max_ub_all = -INF;
    long total_boxes = 0;
    long offset = 0;

    for (long seg = 0; seg <= n_blk; seg++) {
        long rk = rs[seg];
        const Q& a_fr = anchors[seg];
        const Q& b_basis_fr = anchors[seg + 1];
        Arb a_arb = frac_to_arb(a_fr);
        Arb b_phys_arb = seg < n_blk ? frac_to_arb(b_basis_fr) : Arb(2L) * R;

        auto L = legendre_polys_rat(rk - 1);
        Q alpha = Q(2L, 1L) / (b_basis_fr - a_fr);
        Q beta = -Q(2L, 1L) * a_fr / (b_basis_fr - a_fr) - Q(1L, 1L);
        std::vector<Poly> pm_d;
        for (long m = 0; m < rk; m++) pm_d.push_back(poly_compose_affine(L[m], alpha, beta));

        Q c_sum(0L);
        for (long j = seg; j < n_blk; j++) c_sum += c_Bs[j];
        Poly rat_poly{c_sum};
        for (long i = 0; i < rk; i++) {
            const Q& zi = z[offset + i];
            if (!zi.is_zero()) rat_poly = poly_add(rat_poly, poly_scale(pm_d[i], zi));
            for (long j = 0; j < rk; j++) {
                const Q& aij = A_sum[offset + i][offset + j];
                if (!aij.is_zero()) rat_poly = poly_add(rat_poly, poly_scale(poly_mul(pm_d[i], pm_d[j]), aij / Q(2L)));
            }
        }

        long deg_d = std::max(1L, (long)rat_poly.size() - 1);
        std::vector<Arb> coeffs_arb(deg_d + 1, Arb(0L));
        for (size_t k = 0; k < rat_poly.size(); k++) coeffs_arb[k] = frac_to_arb(rat_poly[k]);

        struct Item { Arb lo, hi; long depth; bool terminal; };
        std::vector<Item> stack;
        stack.push_back({a_arb, b_phys_arb, 0, seg == n_blk});
        double seg_max = -INF;
        while (!stack.empty()) {
            Item it = std::move(stack.back());
            stack.pop_back();
            total_boxes++;
            auto M = power_to_bernstein_matrix_arb(deg_d, it.lo, it.hi);
            Arb s_lo = S6_arb_point(it.lo, R);
            // At exact endpoint hi = 2R, S6(2R; R) = 0; at interior hi < 2R, exact Arb evaluation
            Arb s_hi = it.terminal ? Arb(0L) : S6_arb_point(it.hi, R);

            double ub = 0;
            for (long i = 0; i <= deg_d; i++) {
                Arb s(0L);
                for (long k = 0; k <= deg_d; k++) s = s + M[i][k] * coeffs_arb[k];
                // Exact convexity secant upper bound on S_6(d; R) in Bernstein basis:
                Arb sec_i = (Arb(deg_d - i) * s_lo + Arb(i) * s_hi) / Arb(deg_d);
                double bound = arb_upper_f64(s + sec_i);
                if (!std::isfinite(bound)) throw ValueError("nonfinite cap Bernstein bound");
                ub = i == 0 ? bound : pymax(ub, bound);
            }
            if (ub < 0.0) {
                if (ub > seg_max) seg_max = ub;
                continue;
            }
            if (it.depth >= 30)
                throw ValueError("Condition (D) FAILED on segment " + std::to_string(seg) + " [" + py::format_f(it.lo.mid().to_double(), 6) + ", " +
                                 py::format_f(it.hi.mid().to_double(), 6) + "]: ub=" + py::format_e(ub, 3));
            Arb mid = (it.lo + it.hi) / 2L;
            stack.push_back({it.lo, mid, it.depth + 1, false});
            stack.push_back({mid, it.hi, it.depth + 1, it.terminal});
        }
        if (seg_max > max_ub_all) max_ub_all = seg_max;
        offset += rk;
    }
    js::Value out = js::Value::object();
    out.set("passed", js::Value::boolean(true));
    out.set("max_upper_bound", js::Value::real(max_ub_all));
    out.set("boxes", js::Value::integer(total_boxes));
    return out;
}

// ---------- Condition (P): Exact 3D Pair Verification ----------

// np.linspace(-0.5, 0.5, n) for n >= 2: i * step + start, with the last point set to stop.
std::vector<double> linspace_ramp(long n) {
    std::vector<double> r(n);
    if (n <= 1) {
        r.assign(1, 0.0);  // np.array([0.0])
        return r;
    }
    double step = (0.5 - (-0.5)) / (double)(n - 1);
    for (long i = 0; i < n; i++) r[i] = (double)i * step + (-0.5);
    r[n - 1] = 0.5;
    return r;
}

js::Value verify_condition_P(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs, long D,
                             const std::vector<Matrix>& As, const std::vector<Poly>& H_Bs, int pair_max_depth) {
    long n_blk = (long)shells.size();
    std::vector<Q> anchors{Q(2L)};
    for (const auto& s : shells) anchors.push_back(s);
    anchors.push_back(d_end_basis);
    auto P6 = gegenbauer_6d_rat(D);

    std::vector<long> offsets;
    long off = 0;
    std::vector<std::vector<Poly>> seg_polys;
    for (long seg = 0; seg <= n_blk; seg++) {
        long rk = rs[seg];
        offsets.push_back(off);
        off += rk;
        const Q &a_fr = anchors[seg], &b_fr = anchors[seg + 1];
        auto L = legendre_polys_rat(rk - 1);
        Q alpha = Q(2L, 1L) / (b_fr - a_fr);
        Q beta = -Q(2L, 1L) * a_fr / (b_fr - a_fr) - Q(1L, 1L);
        std::vector<Poly> ps;
        for (long m = 0; m < rk; m++) ps.push_back(poly_compose_affine(L[m], alpha, beta));
        seg_polys.push_back(ps);
    }

    long total_boxes = 0;
    js::Value rect_stats = js::Value::array();

    for (long s1 = 0; s1 <= n_blk; s1++)
        for (long s2 = s1; s2 <= n_blk; s2++) {
            long deg_u = D;
            Poly H_active{Q(0L)};
            for (long j = s2; j < n_blk; j++) {
                H_active = poly_add(H_active, H_Bs[j]);
                deg_u = std::max(deg_u, (long)H_Bs[j].size() - 1);
            }
            long d_deg1 = rs[s1] - 1, d_deg2 = rs[s2] - 1;

            QT3 C_rat(d_deg1 + 1, d_deg2 + 1, deg_u + 1);
            long off1 = offsets[s1], off2 = offsets[s2];
            const auto &p1_list = seg_polys[s1], &p2_list = seg_polys[s2];
            for (long k = 0; k <= D; k++) {
                const Matrix& Ak = As[k];
                const Poly& Pk = P6[k];
                std::vector<std::vector<Q>> Qm(d_deg1 + 1, std::vector<Q>(d_deg2 + 1, Q(0L)));
                for (long a = 0; a < rs[s1]; a++) {
                    const Poly& pa = p1_list[a];
                    for (long b = 0; b < rs[s2]; b++) {
                        const Q& v = Ak[off1 + a][off2 + b];
                        if (v.is_zero()) continue;
                        const Poly& pb = p2_list[b];
                        for (size_t ia = 0; ia < pa.size(); ia++) {
                            if (pa[ia].is_zero()) continue;
                            for (size_t ib = 0; ib < pb.size(); ib++)
                                if (!pb[ib].is_zero()) Qm[ia][ib] += v * pa[ia] * pb[ib];
                        }
                    }
                }
                for (size_t iu = 0; iu < Pk.size(); iu++) {
                    if (Pk[iu].is_zero()) continue;
                    for (long ia = 0; ia <= d_deg1; ia++)
                        for (long ib = 0; ib <= d_deg2; ib++)
                            if (!Qm[ia][ib].is_zero()) C_rat(ia, ib, iu) += Qm[ia][ib] * Pk[iu];
                }
            }
            for (size_t iu = 0; iu < H_active.size(); iu++)
                if (!H_active[iu].is_zero()) C_rat(0, 0, iu) += H_active[iu];

            const Q &b1_fr = anchors[s1 + 1], &b2_fr = anchors[s2 + 1];
            Q umax_rect_fr = (b1_fr * b1_fr + b2_fr * b2_fr - Q(4L)) / (Q(2L) * b1_fr * b2_fr);
            double umax_rect_f = pymin(1.0, fraction_upper_f64(umax_rect_fr));
            Q u_hi_root = Q::from_double(umax_rect_f);

            Q d1_lo0 = anchors[s1], d1_hi0 = b1_fr;
            Q d2_lo0 = anchors[s2], d2_hi0 = b2_fr;

            auto [B_root, err_root] = tensor3_monomial_to_bernstein_f64_with_err(C_rat, frac_to_arb(d1_lo0), frac_to_arb(d1_hi0), frac_to_arb(d2_lo0),
                                                                                 frac_to_arb(d2_hi0), frac_to_arb(Q(-1L)), frac_to_arb(u_hi_root));

            std::vector<double> ramp0 = linspace_ramp(d_deg1 > 0 ? d_deg1 + 1 : 1);
            std::vector<double> ramp1 = linspace_ramp(d_deg2 > 0 ? d_deg2 + 1 : 1);
            std::vector<double> ramp2 = linspace_ramp(deg_u > 0 ? deg_u + 1 : 1);

            struct Box { Q d1a, d1b, d2a, d2b, ua, ub; T3 B; double err; long depth; };
            std::vector<Box> stack;
            stack.push_back({d1_lo0, d1_hi0, d2_lo0, d2_hi0, Q(-1L), u_hi_root, B_root, err_root, 0});
            long rect_boxes = 0;
            double rect_max_ub = -INF;

            while (!stack.empty()) {
                Box bx = std::move(stack.back());
                stack.pop_back();
                rect_boxes++;
                total_boxes++;

                if (s1 == s2 && bx.d1a > bx.d2b) continue;

                Arb d1b_arb = frac_to_arb(bx.d1b), d2b_arb = frac_to_arb(bx.d2b);
                Arb um_box_arb = (d1b_arb * d1b_arb + d2b_arb * d2b_arb - Arb(4L)) / (Arb(2L) * d1b_arb * d2b_arb);
                double um_box_hi = pymin(1.0, arb_upper_f64(um_box_arb));
                Q um_box_hi_fr = Q::from_double(um_box_hi);
                if (py::gt(bx.ua, um_box_hi)) continue;

                if (bx.ub > um_box_hi_fr && um_box_hi_fr > bx.ua) {
                    Arb t_arb = (frac_to_arb(um_box_hi_fr) - frac_to_arb(bx.ua)) / (frac_to_arb(bx.ub) - frac_to_arb(bx.ua));
                    double t_clip = pymin(1.0, arb_upper_f64(t_arb));
                    if (t_clip < 0.999999) {
                        auto clipped = clip_bernstein_right_f64(bx.B, bx.err, 2, t_clip);
                        bx.B = std::move(clipped.first);
                        bx.err = clipped.second;
                        bx.ub = bx.ua + Q::from_double(t_clip) * (bx.ub - bx.ua);
                    }
                }

                double poly_ub = outward_max_plus_error(bx.B, bx.err);
                if (poly_ub <= 0.0) {
                    if (poly_ub > rect_max_ub) rect_max_ub = poly_ub;
                    continue;
                }

                Q pad_p(bx.depth + 2, 1L << 51);
                Q d1a_p = bx.d1a - pad_p, d1b_p = bx.d1b + pad_p;
                Q d2a_p = bx.d2a - pad_p, d2b_p = bx.d2b + pad_p;
                Q ua_p = qmax(Q(-1L), bx.ua - pad_p), ub_p = qmin(Q(1L), bx.ub + pad_p);

                double pi_lb = Pi6_2_lower_corner_f64(fraction_upper_f64(d1b_p), fraction_upper_f64(d2b_p), fraction_lower_f64(ua_p), R);
                double diff_corner = outward_sum({poly_ub, -pi_lb});
                if (diff_corner <= 0.0) {
                    if (diff_corner > rect_max_ub) rect_max_ub = diff_corner;
                    continue;
                }

                if (std::min({d_deg1, d_deg2, deg_u}) > 0 && bx.depth >= 3 && py::le(bx.ub - bx.ua, 0.25) && py::le(bx.d1b - bx.d1a, 0.15) &&
                    py::le(bx.d2b - bx.d2a, 0.15)) {
                    Arb d1_iv = arb_box(fraction_lower_f64(d1a_p), fraction_upper_f64(d1b_p));
                    Arb d2_iv = arb_box(fraction_lower_f64(d2a_p), fraction_upper_f64(d2b_p));
                    Arb u_iv = arb_box(fraction_lower_f64(ua_p), fraction_upper_f64(ub_p));
                    auto grad = Pi6_2_grad_arb_box(d1_iv, d2_iv, u_iv, R);
                    if (grad) {
                        Q c1 = (bx.d1a + bx.d1b) / Q(2L);
                        Q c2 = (bx.d2a + bx.d2b) / Q(2L);
                        Q cu = (bx.ua + bx.ub) / Q(2L);
                        std::optional<Arb> pi_c;
                        try {
                            pi_c = Pi6_2_arb_point(frac_to_arb(c1), frac_to_arb(c2), frac_to_arb(cu), R);
                        } catch (const ValueError&) {
                            pi_c.reset();
                        }
                        if (pi_c) {
                            const Arb &g1 = (*grad)[0], &g2 = (*grad)[1], &gu = (*grad)[2];
                            double g1_m = g1.mid().to_double();
                            double g1_r = arb_upper_f64(Arb(g1.rad()) + abs(g1 - Arb::from_double(g1.mid().to_double())));
                            double g2_m = g2.mid().to_double();
                            double g2_r = arb_upper_f64(Arb(g2.rad()) + abs(g2 - Arb::from_double(g2.mid().to_double())));
                            double gu_m = gu.mid().to_double();
                            double gu_r = arb_upper_f64(Arb(gu.rad()) + abs(gu - Arb::from_double(gu.mid().to_double())));
                            double w1 = fraction_upper_f64(bx.d1b - bx.d1a);
                            double w2 = fraction_upper_f64(bx.d2b - bx.d2a);
                            double wu = fraction_upper_f64(bx.ub - bx.ua);
                            double linear1 = g1_m * w1, linear2 = g2_m * w2, linearu = gu_m * wu;
                            bounded_scale({g1_m, g2_m, gu_m, g1_r, g2_r, gu_r, w1, w2, wu, linear1, linear2, linearu});
                            // B_adj = B - linear1 * ramp0 - linear2 * ramp1 - linearu * ramp2
                            T3 B_adj = bx.B;
                            for (int i = 0; i < B_adj.n[0]; i++)
                                for (int j = 0; j < B_adj.n[1]; j++)
                                    for (int k = 0; k < B_adj.n[2]; k++) {
                                        double v = bx.B(i, j, k);
                                        v = v - linear1 * ramp0[i];
                                        v = v - linear2 * ramp1[j];
                                        v = v - linearu * ramp2[k];
                                        B_adj(i, j, k) = v;
                                    }
                            coefficient_scale(B_adj, bx.err);
                            double abs_max = 0.0;
                            bool first = true;
                            for (double x : bx.B.a) {
                                double ax = std::fabs(x);
                                if (first || ax > abs_max) abs_max = ax;
                                first = false;
                            }
                            double lin_scale = pymax(MIN_ROUNDOFF_SCALE,
                                                     outward_sum({abs_max, std::fabs(linear1), std::fabs(linear2), std::fabs(linearu)}));
                            double lin_err = py::nextafter(16.0 * EPSILON * lin_scale, INF);
                            // sum(map(arb, (...))) starts from the int 0
                            Arb drift_sum(0L);
                            for (double x : {std::fabs(g1_m), g1_r, std::fabs(g2_m), g2_r, std::fabs(gu_m), gu_r}) drift_sum = drift_sum + Arb::from_double(x);
                            Arb drift_err = frac_to_arb(pad_p) * drift_sum;
                            double mvt_rem = arb_upper_f64((Arb::from_double(g1_r) * w1 + Arb::from_double(g2_r) * w2 + Arb::from_double(gu_r) * wu) / 2L + drift_err);
                            double center_lb = arb_lower_f64(*pi_c);
                            bounded_scale({lin_err, mvt_rem, center_lb});
                            double bmax = B_adj.a[0];
                            for (double x : B_adj.a) if (x > bmax) bmax = x;
                            double ub_mvt = outward_sum({bmax, -center_lb, bx.err, lin_err, mvt_rem});
                            if (ub_mvt <= 0.0) {
                                if (ub_mvt > rect_max_ub) rect_max_ub = ub_mvt;
                                continue;
                            }
                        }
                    }
                }

                if (bx.depth >= pair_max_depth)
                    throw ValueError("Condition (P) FAILED on rect (" + std::to_string(s1) + "," + std::to_string(s2) + ") box [" + fmt_q6(bx.d1a) + "," +
                                     fmt_q6(bx.d1b) + "]x[" + fmt_q6(bx.d2a) + "," + fmt_q6(bx.d2b) + "]x[" + fmt_q6(bx.ua) + "," + fmt_q6(bx.ub) +
                                     "]: poly_ub=" + py::format_e(poly_ub, 3) + ", pi_lb=" + py::format_e(pi_lb, 3));

                double w1 = fraction_upper_f64(bx.d1b - bx.d1a) * 1.5;
                double w2 = fraction_upper_f64(bx.d2b - bx.d2a) * 1.5;
                double wu = fraction_upper_f64(bx.ub - bx.ua);
                if (wu >= w1 && wu >= w2) {
                    Q um = (bx.ua + bx.ub) / Q(2L);
                    Split sp = split_bernstein_axis_f64(bx.B, bx.err, 2);
                    stack.push_back({bx.d1a, bx.d1b, bx.d2a, bx.d2b, bx.ua, um, std::move(sp.left), sp.err, bx.depth + 1});
                    stack.push_back({bx.d1a, bx.d1b, bx.d2a, bx.d2b, um, bx.ub, std::move(sp.right), sp.err, bx.depth + 1});
                } else if (w1 >= w2) {
                    Q dm = (bx.d1a + bx.d1b) / Q(2L);
                    Split sp = split_bernstein_axis_f64(bx.B, bx.err, 0);
                    stack.push_back({bx.d1a, dm, bx.d2a, bx.d2b, bx.ua, bx.ub, std::move(sp.left), sp.err, bx.depth + 1});
                    stack.push_back({dm, bx.d1b, bx.d2a, bx.d2b, bx.ua, bx.ub, std::move(sp.right), sp.err, bx.depth + 1});
                } else {
                    Q dm = (bx.d2a + bx.d2b) / Q(2L);
                    Split sp = split_bernstein_axis_f64(bx.B, bx.err, 1);
                    stack.push_back({bx.d1a, bx.d1b, bx.d2a, dm, bx.ua, bx.ub, std::move(sp.left), sp.err, bx.depth + 1});
                    stack.push_back({bx.d1a, bx.d1b, dm, bx.d2b, bx.ua, bx.ub, std::move(sp.right), sp.err, bx.depth + 1});
                }
            }
            js::Value st = js::Value::object();
            js::Value rect = js::Value::array();
            rect.push(js::Value::integer(s1));
            rect.push(js::Value::integer(s2));
            st.set("rect", rect);
            st.set("boxes", js::Value::integer(rect_boxes));
            st.set("max_ub", js::Value::real(rect_max_ub));
            rect_stats.push(st);
        }

    js::Value out = js::Value::object();
    out.set("passed", js::Value::boolean(true));
    out.set("total_boxes", js::Value::integer(total_boxes));
    out.set("rects", rect_stats);
    return out;
}

// ---------- Condition (T_b): Exact 3D (+ Active-Pocket Radial) Verification ----------

double pi6_3_ub_arb_on_u_box_original(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
                                      const Arb& R, const Arb& R_sq, std::optional<double> target_ub) {
    Arb h1 = Arb::from_double(d1) / 2L, h2 = Arb::from_double(d2) / 2L, h3 = Arb::from_double(d3) / 2L;
    Arb a_hi_a = Arb::from_double(a_hi), b_hi_a = Arb::from_double(b_hi), c_hi_a = Arb::from_double(c_hi);

    // Test 1: Weighted Cauchy-Schwarz with w = (1, 1, 1)
    Arb den1 = Arb(3L) + Arb(2L) * (a_hi_a + b_hi_a + c_hi_a);
    if (den1 > Arb(0L)) {
        Arb cs1 = py::pow(h1 + h2 + h3, 2L) / den1;
        if (cs1 >= R_sq) return 0.0;
    }

    // Test 2: Weighted Cauchy-Schwarz with midpoint dual weights w >= 0
    double am = 0.5 * (a_lo + a_hi);
    double bm = 0.5 * (b_lo + b_hi);
    double cm = 0.5 * (c_lo + c_hi);
    double det_m = 1.0 - am * am - bm * bm - cm * cm + 2.0 * am * bm * cm;
    if (det_m > 1e-9) {
        double c11 = 1.0 - cm * cm;
        double c22 = 1.0 - bm * bm;
        double c33 = 1.0 - am * am;
        double c12 = bm * cm - am;
        double c13 = am * cm - bm;
        double c23 = am * bm - cm;
        double h1f = 0.5 * d1, h2f = 0.5 * d2, h3f = 0.5 * d3;
        double w1 = pymax(0.0, c11 * h1f + c12 * h2f + c13 * h3f);
        double w2 = pymax(0.0, c12 * h1f + c22 * h2f + c23 * h3f);
        double w3 = pymax(0.0, c13 * h1f + c23 * h2f + c33 * h3f);
        if (w1 + w2 + w3 > 1e-12) {
            Arb wa1 = Arb::from_double(w1), wa2 = Arb::from_double(w2), wa3 = Arb::from_double(w3);
            Arb den_w = wa1 * wa1 + wa2 * wa2 + wa3 * wa3 + Arb(2L) * (wa1 * wa2 * a_hi_a + wa1 * wa3 * b_hi_a + wa2 * wa3 * c_hi_a);
            if (den_w > Arb(0L)) {
                Arb cs_w = py::pow(wa1 * h1 + wa2 * h2 + wa3 * h3, 2L) / den_w;
                if (cs_w >= R_sq) return 0.0;
            }
        }
    }

    // Test 3: Exact 1-line 6D simplex upper bound on 200-bit Arb box
    double ub_simp = INF;
    Arb U12 = arb_box(a_lo, a_hi);
    Arb U13 = arb_box(b_lo, b_hi);
    Arb U23 = arb_box(c_lo, c_hi);
    Arb detG = Arb(1L) - U12 * U12 - U13 * U13 - U23 * U23 + Arb(2L) * U12 * U13 * U23;
    if (detG > Arb(0L)) {
        Arb C11 = Arb(1L) - U23 * U23;
        Arb C22 = Arb(1L) - U13 * U13;
        Arb C33 = Arb(1L) - U12 * U12;
        Arb C12 = U13 * U23 - U12;
        Arb C13 = U12 * U23 - U13;
        Arb C23 = U12 * U13 - U23;
        Arb lam1 = (C11 * h1 + C12 * h2 + C13 * h3) / detG;
        Arb lam2 = (C12 * h1 + C22 * h2 + C23 * h3) / detG;
        Arb lam3 = (C13 * h1 + C23 * h2 + C33 * h3) / detG;
        if (lam1 > Arb(0L) && lam2 > Arb(0L) && lam3 > Arb(0L)) {
            Arb p0_sq = h1 * lam1 + h2 * lam2 + h3 * lam3;
            if (p0_sq >= R_sq) return 0.0;
            double rem_hi = arb_upper_f64(R_sq - p0_sq);
            if (rem_hi <= 0.0) return 0.0;
            Arb denom = Arb(945L) * lam1 * lam2 * lam3 * detG.sqrt();
            if (denom > Arb(0L)) {
                Arb rem_a = Arb::from_double(rem_hi);
                ub_simp = arb_upper_f64((Arb(4L) * Arb::pi()) * py::pow(rem_a, 4L) * rem_a.sqrt() / denom);
                if (target_ub && ub_simp <= *target_ub) return ub_simp;
            }
        }
    }

    // Test 4: Pairwise cap upper bound fallback
    double p12 = Pi6_2_upper_corner_f64(d1, d2, a_hi, R);
    if (p12 == 0.0) return 0.0;
    if (target_ub && p12 <= *target_ub) return p12;
    double p13 = Pi6_2_upper_corner_f64(d1, d3, b_hi, R);
    if (p13 == 0.0) return 0.0;
    if (target_ub && p13 <= *target_ub) return p13;
    double p23 = Pi6_2_upper_corner_f64(d2, d3, c_hi, R);
    if (p23 == 0.0) return 0.0;
    return pymin(pymin(pymin(p12, p13), p23), ub_simp);
}

namespace {
struct V6 {
    static Arb arb_box(double lo, double hi) { return d6::arb_box(lo, hi); }
    static double arb_upper_f64(const Arb& x) { return d6::arb_upper_f64(x); }
    static double arb_lower_f64(const Arb& x) { return d6::arb_lower_f64(x); }
};
using Quad6 = quad::Bound<V6, 6>;
}  // namespace

double pi6_3_ub_arb_on_u_box(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
                             const Arb& R, const Arb& R_sq, std::optional<double> target_ub) {
    std::array<double, 6> bd = {a_lo, a_hi, b_lo, b_hi, c_lo, c_hi};
    double improved = Quad6::arb_simplex_bound_v3(d1, d2, d3, bd, R, R_sq, target_ub);
    if (improved == 0. || (target_ub && improved <= *target_ub)) return improved;
    return pymin(improved, pi6_3_ub_arb_on_u_box_original(d1, d2, d3, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target_ub));
}

js::Value triple_geometry_extension() {
    js::Value v = js::Value::object();
    v.set("extension", js::Value::str("quadratic-simplex-moments-v3.2"));
    v.set("dimension", js::Value::integer(6));
    v.set("old_fallbacks_retained", js::Value::boolean(true));
    v.set("exact_simplex_first_two_moments", js::Value::boolean(true));
    v.set("curvature_bound_proved", js::Value::boolean(true));
    v.set("moment_bound_tried_first", js::Value::boolean(true));
    v.set("subdivision_fallback_retained", js::Value::boolean(true));
    return v;
}

std::string quadratic_module_sha256() { return srchash::COMMON_QUADRATIC_HPP; }

bool check_radial_pocket_on_u_box(double poly_ub, double d_lo, double d_hi, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
                                  const Arb& R, const Arb& R_sq, long max_rad_nodes) {
    double target = -poly_ub;
    Q d_lo_fr = Q::from_double(d_lo);
    Q d_hi_fr = Q::from_double(d_hi);
    if (d_lo_fr <= Q(2L)) {
        double pi_fast = pi6_3_ub_arb_on_u_box(2.0, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
        if (outward_sum({poly_ub, pi_fast}) <= 0.0) return true;
        if (c_hi <= 0.5) return false;
    } else {
        double p1 = pi6_3_ub_arb_on_u_box(fraction_lower_f64(d_lo_fr), 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
        if (outward_sum({poly_ub, p1}) <= 0.0) {
            double p2 = pi6_3_ub_arb_on_u_box(2.0, fraction_lower_f64(d_lo_fr), 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
            if (outward_sum({poly_ub, p2}) <= 0.0) {
                double p3 = pi6_3_ub_arb_on_u_box(2.0, 2.0, fraction_lower_f64(d_lo_fr), a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
                if (outward_sum({poly_ub, p3}) <= 0.0) return true;
            }
        }
    }

    struct RB { Q d1a, d1b, d2a, d2b, d3a, d3b; long rdepth; };
    std::vector<RB> stack;
    if (d_lo_fr <= Q(2L)) {
        stack.push_back({Q(2L), d_hi_fr, Q(2L), d_hi_fr, Q(2L), d_hi_fr, 0});
    } else {
        stack.push_back({d_lo_fr, d_hi_fr, Q(2L), d_hi_fr, Q(2L), d_hi_fr, 0});
        stack.push_back({Q(2L), d_hi_fr, d_lo_fr, d_hi_fr, Q(2L), d_hi_fr, 0});
        stack.push_back({Q(2L), d_hi_fr, Q(2L), d_hi_fr, d_lo_fr, d_hi_fr, 0});
    }

    long nodes = 0;
    auto amax = [](double x, double y) {
        Arb ax = Arb::from_double(x), ay = Arb::from_double(y);
        return arb_upper_f64((ax * ax + ay * ay - Arb(4L)) / (Arb(2L) * ax * ay));
    };
    while (!stack.empty()) {
        RB b = std::move(stack.back());
        stack.pop_back();
        nodes++;
        if (nodes > max_rad_nodes) return false;

        double d1b_f = fraction_upper_f64(b.d1b), d2b_f = fraction_upper_f64(b.d2b), d3b_f = fraction_upper_f64(b.d3b);
        if (a_lo > 0.5) {
            double am12 = amax(d1b_f, d2b_f);
            if (am12 < a_lo) continue;
        }
        if (b_lo > 0.5) {
            double am13 = amax(d1b_f, d3b_f);
            if (am13 < b_lo) continue;
        }
        if (c_lo > 0.5) {
            double am23 = amax(d2b_f, d3b_f);
            if (am23 < c_lo) continue;
        }

        double pi_ub = pi6_3_ub_arb_on_u_box(fraction_lower_f64(b.d1a), fraction_lower_f64(b.d2a), fraction_lower_f64(b.d3a), a_lo, a_hi, b_lo, b_hi,
                                             c_lo, c_hi, R, R_sq, target);
        if (std::isfinite(pi_ub) && pi_ub <= -poly_ub) continue;

        if (b.rdepth >= 36) return false;

        Q w1 = b.d1b - b.d1a, w2 = b.d2b - b.d2a, w3 = b.d3b - b.d3a;
        if (w1 >= w2 && w1 >= w3) {
            Q m = (b.d1a + b.d1b) / Q(2L);
            stack.push_back({b.d1a, m, b.d2a, b.d2b, b.d3a, b.d3b, b.rdepth + 1});
            stack.push_back({m, b.d1b, b.d2a, b.d2b, b.d3a, b.d3b, b.rdepth + 1});
        } else if (w2 >= w3) {
            Q m = (b.d2a + b.d2b) / Q(2L);
            stack.push_back({b.d1a, b.d1b, b.d2a, m, b.d3a, b.d3b, b.rdepth + 1});
            stack.push_back({b.d1a, b.d1b, m, b.d2b, b.d3a, b.d3b, b.rdepth + 1});
        } else {
            Q m = (b.d3a + b.d3b) / Q(2L);
            stack.push_back({b.d1a, b.d1b, b.d2a, b.d2b, b.d3a, m, b.rdepth + 1});
            stack.push_back({b.d1a, b.d1b, b.d2a, b.d2b, m, b.d3b, b.rdepth + 1});
        }
    }
    return true;
}

namespace {
struct Node {
    double key;  // -outward_max_plus_error(B, err)
    long uid;
    Q a0, a1, b0, b1, c0, c1;
    T3 B;
    double err;
    T3 G;
    double gerr;
    long depth;
};
struct NodeOrder {  // heapq pops the smallest (key, uid)
    bool operator()(const Node* x, const Node* y) const {
        if (x->key < y->key) return false;
        if (y->key < x->key) return true;
        return x->uid > y->uid;
    }
};
}  // namespace

polylemma::Namespace lemma_namespace() {
    polylemma::Namespace V;
    V.build_RB_monomial_3d = build_RB_monomial_3d;
    V.convert = [](const QT3& C, const Q& lo0, const Q& hi0, const Q& lo1, const Q& hi1, const Q& lo2, const Q& hi2) {
        return tensor3_monomial_to_bernstein_f64_with_err(C, frac_to_arb(lo0), frac_to_arb(hi0), frac_to_arb(lo1), frac_to_arb(hi1), frac_to_arb(lo2),
                                                          frac_to_arb(hi2));
    };
    V.arb_upper_f64 = arb_upper_f64;
    V.arb_lower_f64 = arb_lower_f64;
    V.frac_to_arb = frac_to_arb;
    V.fraction_upper_f64 = fraction_upper_f64;
    return V;
}

js::Value prove_polynomial_lemma(const Arb& R, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs,
                                 const std::vector<Block>& Bs) {
    return polylemma::prove(lemma_namespace(), 6, R, R_sq, shells, degs, Bs);
}

// widest(): first index of the largest width; split_bounds(): side 0 keeps the lower half.
static int widest(const std::array<Q, 6>& b) {
    Q w0 = b[1] - b[0], w1 = b[3] - b[2], w2 = b[5] - b[4];
    int k = 0;
    Q best = w0;
    if (w1 > best) { k = 1; best = w1; }
    if (w2 > best) { k = 2; }
    return k;
}
static std::array<Q, 6> split_bounds(const std::array<Q, 6>& b, int axis, int side) {
    std::array<Q, 6> r = b;
    Q mid = (b[2 * axis] + b[2 * axis + 1]) / Q(2L);
    r[2 * axis + (side ? 0 : 1)] = mid;
    return r;
}

js::Value verify_condition_T(const Arb& R, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs, const std::vector<Block>& Bs,
                             const TOptions& options) {
    long n_blk = (long)shells.size();
    // Python -O strips the lemma's assertions, so prove() returns and the guard then refuses. In C++
    // the analog is a build with NDEBUG (or the guard controls' optimized probe); refuse before the
    // lemma runs, with the same guard message.
    if (polylemma::built_with_ndebug() || options.lemma == d5::LemmaMode::kOptimized)
        throw ValueError("Condition (T_polynomial) FAILED: lemma guard: Python -O strips the lemma's own assertions (C++: NDEBUG build)");
    js::Value poly_lemma;
    try {
        if (options.lemma == d5::LemmaMode::kStubModule || options.lemma == d5::LemmaMode::kStubFunction) {
            poly_lemma = js::Value::object();
            poly_lemma.set("status", js::Value::str("LEMMA_DISABLED"));
        } else {
            poly_lemma = prove_polynomial_lemma(R, R_sq, shells, degs, Bs);
        }
    } catch (const py::AssertionError& e) {
        throw ValueError(std::string("Condition (T_polynomial) FAILED: ") + e.what());
    }
    if (options.lemma == d5::LemmaMode::kStubModule) throw ValueError("Condition (T_polynomial) FAILED: lemma guard: polynomial helper module missing or changed");
    if (options.lemma == d5::LemmaMode::kStubFunction) throw ValueError("Condition (T_polynomial) FAILED: lemma guard: prove() is not the hash-pinned helper function");
    js::Value poly_guard = polylemma::require_lemma(poly_lemma, 6, shells, degs, Bs, options.lemma == d5::LemmaMode::kOptimized);
    const double poly_cap = 0.0;
    std::vector<QT3> RB_tensors;
    for (long j = 0; j < n_blk; j++) RB_tensors.push_back(build_RB_monomial_3d(Bs[j], degs[j]));

    QT3 G_mono(3, 3, 3);
    G_mono(0, 0, 0) = Q(1L);
    G_mono(2, 0, 0) = Q(-1L);
    G_mono(0, 2, 0) = Q(-1L);
    G_mono(0, 0, 2) = Q(-1L);
    G_mono(1, 1, 1) = Q(2L);

    js::Value shell_stats = js::Value::array();
    long total_boxes = 0;

    std::vector<long> shells_to_run;
    if (options.component) shells_to_run.push_back(options.component->shell_index);
    else
        for (long b = 0; b < n_blk; b++)
            if (b != options.skip_shell) shells_to_run.push_back(b);

    for (long b : shells_to_run) {
        Q d_lo_fr = b == 0 ? Q(2L) : shells[b - 1];
        const Q& d_hi_fr = shells[b];
        double d_lo_f = fraction_lower_f64(d_lo_fr);
        double d_hi_f = fraction_upper_f64(d_hi_fr);
        Q umax_fr = Q(1L) - Q(2L) / (d_hi_fr * d_hi_fr);
        double umax_f = fraction_upper_f64(umax_fr);

        long deg_b = 0;
        for (long j = b; j < n_blk; j++) deg_b = std::max(deg_b, degs[j]);
        QT3 C_b(deg_b + 1, deg_b + 1, deg_b + 1);
        for (long j = b; j < n_blk; j++) {
            long dj = degs[j];
            const QT3& Tj = RB_tensors[j];
            for (long p = 0; p <= dj; p++)
                for (long q = 0; q <= dj; q++)
                    for (long r = 0; r <= dj; r++)
                        if (!Tj(p, q, r).is_zero()) C_b(p, q, r) += Tj(p, q, r);
        }

        Q umax_box_fr = Q::from_double(umax_f);
        py::require(umax_box_fr >= umax_fr);
        Arb m1 = frac_to_arb(Q(-1L)), ub_ = frac_to_arb(umax_box_fr);
        auto [B_root, err_root] = tensor3_monomial_to_bernstein_f64_with_err(C_b, m1, ub_, m1, ub_, m1, ub_);
        auto [G_root, gerr_root] = tensor3_monomial_to_bernstein_f64_with_err(G_mono, m1, ub_, m1, ub_, m1, ub_);

        double cs_sum_thresh = arb_lower_f64(py::pow(Arb(4L) + frac_to_arb(d_lo_fr), 2L) / (Arb(8L) * R_sq) - Arb(3L) / Arb(2L));
        double pair_u_thresh = arb_lower_f64(Arb(2L) / R_sq - Arb(1L));

        long uid = 0;
        std::deque<Node> storage;
        std::priority_queue<Node*, std::vector<Node*>, NodeOrder> heap;
        auto push = [&](Node n) { storage.push_back(std::move(n)); heap.push(&storage.back()); };
        push(Node{-outward_max_plus_error(B_root, err_root), uid, Q(-1L), umax_box_fr, Q(-1L), umax_box_fr, Q(-1L), umax_box_fr, B_root, err_root, G_root,
                  gerr_root, 0});
        uid += 1;
        if (options.component) {
            // canonical_T_components_d6.restrict_heap: walk the component path with the same splits.
            Node* n0 = heap.top();
            heap.pop();
            py::require(heap.empty());
            py::require(n0->uid == 0 && n0->depth == 0);
            std::array<Q, 6> bounds = {n0->a0, n0->a1, n0->b0, n0->b1, n0->c0, n0->c1};
            py::require(bounds == options.component->root);
            T3 B = n0->B, G = n0->G;
            double err = n0->err, gerr = n0->gerr;
            long depth = n0->depth;
            for (const auto& [axis, side] : options.component->path) {
                py::require(axis == widest(bounds));
                py::require(side == 0 || side == 1);
                Split sb = split_bernstein_axis_f64(B, err, (int)axis);
                Split sg = split_bernstein_axis_f64(G, gerr, (int)axis);
                B = side == 0 ? std::move(sb.left) : std::move(sb.right);
                G = side == 0 ? std::move(sg.left) : std::move(sg.right);
                err = sb.err;
                gerr = sg.err;
                bounds = split_bounds(bounds, (int)axis, (int)side);
                depth += 1;
            }
            py::require(bounds == options.component->box);
            storage.clear();
            push(Node{-outward_max_plus_error(B, err), 0, bounds[0], bounds[1], bounds[2], bounds[3], bounds[4], bounds[5], B, err, G, gerr, depth});
        }
        long b_boxes = 0, b_active_checks = 0;
        double b_max_poly_zero_region = -INF;

        while (!heap.empty()) {
            Node* np = heap.top();
            heap.pop();
            Q a0 = np->a0, a1 = np->a1, b0 = np->b0, b1 = np->b1, c0 = np->c0, c1 = np->c1;
            T3 B = std::move(np->B), G = std::move(np->G);
            double err = np->err, gerr = np->gerr;
            long depth = np->depth;
            b_boxes++;
            total_boxes++;

            if (a0 > b1 || b0 > c1) continue;
            if (outward_max_plus_error(G, gerr) < 0.0) continue;

            Q pad_t(depth + 2, 1L << 51);
            Q a0_p = qmax(Q(-1L), a0 - pad_t), a1_p = qmin(Q(1L), a1 + pad_t);
            Q b0_p = qmax(Q(-1L), b0 - pad_t), b1_p = qmin(Q(1L), b1 + pad_t);
            Q c0_p = qmax(Q(-1L), c0 - pad_t), c1_p = qmin(Q(1L), c1 + pad_t);
            double poly_ub = pymin(outward_max_plus_error(B, err), poly_cap);

            // Fraction.from_float(pair_u_thresh) and (cs_sum_thresh) are evaluated lazily, as in Python.
            auto zero_region = [&]() {
                if (a1_p <= Q::from_double(pair_u_thresh)) return true;
                return (a1_p + b1_p + c1_p) <= Q::from_double(cs_sum_thresh);
            };
            if (poly_ub <= 0.0 && zero_region()) {
                if (poly_ub > b_max_poly_zero_region) b_max_poly_zero_region = poly_ub;
                continue;
            }

            Arb A_iv = arb_box(fraction_lower_f64(a0_p), fraction_upper_f64(a1_p));
            Arb B_iv = arb_box(fraction_lower_f64(b0_p), fraction_upper_f64(b1_p));
            Arb ab_iv = A_iv * B_iv;
            double rad_sq_hi = pymax(0.0, arb_upper_f64((Arb(1L) - A_iv * A_iv) * (Arb(1L) - B_iv * B_iv)));
            Arb rad_hi = Arb::from_double(rad_sq_hi).sqrt();
            double c_psd_lo = arb_lower_f64(ab_iv - rad_hi);
            double c_psd_hi = arb_upper_f64(ab_iv + rad_hi);
            Q c_req_lo = c0;
            if (b0_p > c_req_lo) c_req_lo = b0_p;
            Q cpl = Q::from_double(c_psd_lo);
            if (cpl > c_req_lo) c_req_lo = cpl;
            Q c_req_hi = qmin(c1, Q::from_double(c_psd_hi));
            if (c_req_lo > c_req_hi) continue;

            bool clipped = false;
            Q cw = c1 - c0;
            if (cw > Q(1L, 1000000000000L) && c_req_hi < c1 - Q(1L, 20L) * cw) {
                double t_r = pymin(1.0, arb_upper_f64((frac_to_arb(c_req_hi) - frac_to_arb(c0)) / (frac_to_arb(c1) - frac_to_arb(c0))));
                if (t_r < 0.999999) {
                    auto cb = clip_bernstein_right_f64(B, err, 2, t_r);
                    auto cg = clip_bernstein_right_f64(G, gerr, 2, t_r);
                    B = std::move(cb.first); err = cb.second;
                    G = std::move(cg.first); gerr = cg.second;
                    c1 = c0 + Q::from_double(t_r) * (c1 - c0);
                    cw = c1 - c0;
                    clipped = true;
                }
            }
            if (cw > Q(1L, 1000000000000L) && c_req_lo > c0 + Q(1L, 20L) * cw) {
                double len_l = pymin(1.0, arb_upper_f64((frac_to_arb(c1) - frac_to_arb(c_req_lo)) / (frac_to_arb(c1) - frac_to_arb(c0))));
                if (len_l < 0.999999) {
                    auto cb = clip_bernstein_left_by_len_f64(B, err, 2, len_l);
                    auto cg = clip_bernstein_left_by_len_f64(G, gerr, 2, len_l);
                    B = std::move(cb.first); err = cb.second;
                    G = std::move(cg.first); gerr = cg.second;
                    c0 = c1 - Q::from_double(len_l) * (c1 - c0);
                    clipped = true;
                }
            }

            if (clipped) {
                poly_ub = pymin(outward_max_plus_error(B, err), poly_cap);
                c0_p = qmax(Q(-1L), c0 - pad_t);
                c1_p = qmin(Q(1L), c1 + pad_t);
                if (poly_ub <= 0.0 && zero_region()) {
                    if (poly_ub > b_max_poly_zero_region) b_max_poly_zero_region = poly_ub;
                    continue;
                }
            }

            if (poly_ub < 0.0 && !zero_region()) {
                b_active_checks++;
                double wmax = fraction_upper_f64(a1 - a0);
                wmax = pymax(wmax, fraction_upper_f64(b1 - b0));
                wmax = pymax(wmax, fraction_upper_f64(c1 - c0));
                long max_rad = wmax <= 0.06 ? 250 : 25;
                if (check_radial_pocket_on_u_box(poly_ub, d_lo_f, d_hi_f, fraction_lower_f64(a0_p), fraction_upper_f64(a1_p), fraction_lower_f64(b0_p),
                                                 fraction_upper_f64(b1_p), fraction_lower_f64(c0_p), fraction_upper_f64(c1_p), R, R_sq, max_rad))
                    continue;
            }

            if (poly_ub > 0.0) {
                const std::pair<int, const Q*> as[2] = {{0, &a0}, {-1, &a1}};
                const std::pair<int, const Q*> bs[2] = {{0, &b0}, {-1, &b1}};
                const std::pair<int, const Q*> cs[2] = {{0, &c0}, {-1, &c1}};
                for (const auto& [ia, av] : as)
                    for (const auto& [ib, bv] : bs)
                        for (const auto& [ic, cv] : cs) {
                            int i = ia < 0 ? B.n[0] - 1 : ia, j = ib < 0 ? B.n[1] - 1 : ib, k = ic < 0 ? B.n[2] - 1 : ic;
                            if (*av <= *bv && *bv <= *cv && B(i, j, k) - err > 1e-12) {
                                double av_f = fraction_upper_f64(*av), bv_f = fraction_upper_f64(*bv), cv_f = fraction_upper_f64(*cv);
                                double det_v = 1.0 - av_f * av_f - bv_f * bv_f - cv_f * cv_f + 2.0 * av_f * bv_f * cv_f;
                                if (det_v > 1e-10)
                                    throw ValueError("Condition (T_" + std::to_string(b) + ") FAILED at PSD vertex (" + fmt_q6(*av) + "," + fmt_q6(*bv) + "," +
                                                     fmt_q6(*cv) + "): val=" + py::format_e(B(i, j, k), 3) + " > 0");
                            }
                        }
            }

            if (depth >= 60)
                throw ValueError("Condition (T_" + std::to_string(b) + ") FAILED on box [" + fmt_q6(a0) + "," + fmt_q6(a1) + "]x[" + fmt_q6(b0) + "," +
                                 fmt_q6(b1) + "]x[" + fmt_q6(c0) + "," + fmt_q6(c1) + "]: poly_ub=" + py::format_e(poly_ub, 3));

            Q wa = a1 - a0, wb = b1 - b0, wc = c1 - c0;
            if (wa >= wb && wa >= wc) {
                Q am = (a0 + a1) / Q(2L);
                Split sb = split_bernstein_axis_f64(B, err, 0);
                Split sg = split_bernstein_axis_f64(G, gerr, 0);
                push(Node{-outward_max_plus_error(sb.left, sb.err), uid, a0, am, b0, b1, c0, c1, sb.left, sb.err, sg.left, sg.err, depth + 1}); uid++;
                push(Node{-outward_max_plus_error(sb.right, sb.err), uid, am, a1, b0, b1, c0, c1, sb.right, sb.err, sg.right, sg.err, depth + 1}); uid++;
            } else if (wb >= wc) {
                Q bm = (b0 + b1) / Q(2L);
                Split sb = split_bernstein_axis_f64(B, err, 1);
                Split sg = split_bernstein_axis_f64(G, gerr, 1);
                push(Node{-outward_max_plus_error(sb.left, sb.err), uid, a0, a1, b0, bm, c0, c1, sb.left, sb.err, sg.left, sg.err, depth + 1}); uid++;
                push(Node{-outward_max_plus_error(sb.right, sb.err), uid, a0, a1, bm, b1, c0, c1, sb.right, sb.err, sg.right, sg.err, depth + 1}); uid++;
            } else {
                Q cm = (c0 + c1) / Q(2L);
                Split sb = split_bernstein_axis_f64(B, err, 2);
                Split sg = split_bernstein_axis_f64(G, gerr, 2);
                push(Node{-outward_max_plus_error(sb.left, sb.err), uid, a0, a1, b0, b1, c0, cm, sb.left, sb.err, sg.left, sg.err, depth + 1}); uid++;
                push(Node{-outward_max_plus_error(sb.right, sb.err), uid, a0, a1, b0, b1, cm, c1, sb.right, sb.err, sg.right, sg.err, depth + 1}); uid++;
            }
        }

        js::Value st = js::Value::object();
        st.set("shell_index", js::Value::integer(b));
        st.set("d_lo", js::Value::str(d_lo_fr.str()));
        st.set("d_hi", js::Value::str(d_hi_fr.str()));
        st.set("umax", js::Value::str(umax_fr.str()));
        st.set("boxes", js::Value::integer(b_boxes));
        st.set("active_pocket_checks", js::Value::integer(b_active_checks));
        st.set("max_zero_region_ub", js::Value::real(b_max_poly_zero_region));
        shell_stats.push(st);
    }

    js::Value out = js::Value::object();
    out.set("polynomial_nonpositivity_lemma", poly_lemma);
    out.set("polynomial_lemma_guard", poly_guard);
    out.set("passed", js::Value::boolean(true));
    out.set("total_boxes", js::Value::integer(total_boxes));
    out.set("shells", shell_stats);
    return out;
}

// ---------- Top-Level Independent Verifier ----------

void density_check(const Arb& radius, const Q& cap, const Q& claim, Arb* cell_out, Arb* density_out) {
    Arb cell = V6_arb(radius) - frac_to_arb(cap);
    if (!(cell > Arb(0L))) throw ValueError("Non-positive truncated cell volume lower bound");
    Arb density = V6_arb(Arb(1L)) / cell;
    if (!(density < frac_to_arb(claim)))
        throw ValueError("Arb density " + density.str() + " is NOT strictly below claimed " + claim.str());
    if (cell_out) *cell_out = cell;
    if (density_out) *density_out = density;
}

static const js::Value& get_or_null(const js::Value& d, std::string_view k) {
    static const js::Value none;
    const js::Value* p = d.get(std::string(k));
    return p ? *p : none;
}

static std::string py_repr_value(const js::Value& v) {
    if (v.is_str()) return js::py_repr_str(v.s);
    if (v.is_float()) return py::float_repr(v.f);
    if (v.is_bool()) return v.b ? "True" : "False";
    if (v.is_null()) return "None";
    return js::dump(v);
}

// os.path.relpath(path, start) for absolute, normalized paths.
static std::string relpath(const std::string& path, const std::string& start) {
    auto split = [](const std::string& p) {
        std::vector<std::string> parts;
        size_t i = 0;
        while (i < p.size()) {
            size_t j = p.find('/', i);
            if (j == std::string::npos) j = p.size();
            if (j > i) parts.push_back(p.substr(i, j - i));
            i = j + 1;
        }
        return parts;
    };
    auto a = split(path), b = split(start);
    size_t k = 0;
    while (k < a.size() && k < b.size() && a[k] == b[k]) k++;
    std::vector<std::string> out;
    for (size_t i = k; i < b.size(); i++) out.push_back("..");
    for (size_t i = k; i < a.size(); i++) out.push_back(a[i]);
    if (out.empty()) return ".";
    std::string r;
    for (size_t i = 0; i < out.size(); i++) r += (i ? "/" : "") + out[i];
    return r;
}

js::Value verify_certificate(const std::string& cert_path, const std::string* receipt_path, bool verbose, const Hooks& hooks) {
    double t0 = util::now();
    check_binary64_environment();
    std::string cert_file = util::resolve(cert_path);
    std::string payload = util::read_file(cert_file);
    js::ParseOptions po;
    po.reject_duplicate_keys = true;
    po.reject_constants = true;
    po.duplicate_message = "duplicate JSON field";
    po.constant_message = "nonstandard JSON number";
    js::Value data = js::parse_bytes(payload, po);
    std::string certificate_sha256 = util::sha256_hex(payload);

    if (!data.is_object()) throw ValueError("Certificate JSON root must be an object");
    const js::Value& ctype = get_or_null(data, "certificate_type");
    if (!(ctype.is_str() && ctype.s == "d6_coupled_nested_bonferroni_v1")) throw ValueError("Unsupported certificate_type: " + py_repr_value(ctype));
    if (parse_pos_int(get_or_null(data, "dimension"), "dimension") != 6) throw ValueError("dimension must be 6");

    Q R_sq_fr = parse_rat(get_or_null(data, "R_sq"), "R_sq");
    if (!(Q(3L, 2L) < R_sq_fr && R_sq_fr < Q(2L, 1L))) throw ValueError("R_sq must lie in (3/2, 2), got " + R_sq_fr.str());

    const js::Value& raw_shells = get_or_null(data, "shells");
    if (!raw_shells.is_array() || raw_shells.arr.empty()) throw ValueError("shells must be a non-empty list");
    std::vector<Q> shells;
    for (size_t i = 0; i < raw_shells.arr.size(); i++) shells.push_back(parse_rat(raw_shells.arr[i], "shells[" + std::to_string(i) + "]"));
    if (shells[0] <= Q(2L)) throw ValueError("shells[0] must be > 2");
    for (size_t i = 0; i + 1 < shells.size(); i++)
        if (shells[i] >= shells[i + 1]) throw ValueError("shells must be strictly increasing");
    Q d3_sq_exact = Q(12L, 1L) - Q(4L, 1L) / (R_sq_fr - Q(1L));
    if (shells.back() * shells.back() < d3_sq_exact)
        throw ValueError("Outer shell^2 " + (shells.back() * shells.back()).str() + " < d3^2 = " + d3_sq_exact.str());
    if (shells.back() * shells.back() >= Q(4L) * R_sq_fr) throw ValueError("Outer shell must be < 2R");

    Q d_end_basis = parse_rat(get_or_null(data, "d_end_basis"), "d_end_basis");
    if (d_end_basis <= Q(0L) || d_end_basis * d_end_basis < Q(4L) * R_sq_fr) throw ValueError("d_end_basis must be >= 2R");
    if (d_end_basis * d_end_basis >= Q(8L)) throw ValueError("d_end_basis must be < 2*sqrt(2) for the pair ceiling");

    long n_blk = (long)shells.size();
    const js::Value& raw_degs = get_or_null(data, "degs");
    if (!raw_degs.is_array() || (long)raw_degs.arr.size() != n_blk) throw ValueError("degs must match len(shells)");
    std::vector<long> degs;
    for (size_t i = 0; i < raw_degs.arr.size(); i++) degs.push_back(parse_pos_int(raw_degs.arr[i], "degs[" + std::to_string(i) + "]", true));

    long D = parse_pos_int(get_or_null(data, "D"), "D", true);
    const js::Value& raw_rs = get_or_null(data, "rs");
    if (!raw_rs.is_array() || (long)raw_rs.arr.size() != n_blk + 1) throw ValueError("rs must have length len(shells) + 1");
    std::vector<long> rs;
    for (size_t i = 0; i < raw_rs.arr.size(); i++) rs.push_back(parse_pos_int(raw_rs.arr[i], "rs[" + std::to_string(i) + "]"));
    long max_deg = *std::max_element(degs.begin(), degs.end()), max_rs = *std::max_element(rs.begin(), rs.end());
    if (std::max({D, 2 * max_deg, max_rs - 1}) > MAX_BERNSTEIN_DEGREE) throw ValueError("unsupported Bernstein tensor degree");
    long r_tot = 0;
    for (long r : rs) r_tot += r;

    Matrix M0 = parse_sym_matrix(get_or_null(data, "M0"), r_tot + 1, "M0");
    const js::Value& raw_As = get_or_null(data, "As");
    if (!raw_As.is_array() || (long)raw_As.arr.size() != D + 1) throw ValueError("As must have length D+1=" + std::to_string(D + 1));
    std::vector<Matrix> As;
    for (long k = 0; k <= D; k++) As.push_back(parse_sym_matrix(raw_As.arr[k], r_tot, "As[" + std::to_string(k) + "]"));
    for (long i = 0; i < r_tot; i++)
        for (long j = 0; j < r_tot; j++)
            if (As[0][i][j] != M0[i][j]) throw ValueError("As[0] != M0[:r,:r] at (" + std::to_string(i) + "," + std::to_string(j) + ")");
    std::vector<Q> z;
    for (long i = 0; i < r_tot; i++) z.push_back(M0[i][r_tot]);
    Q t_fr = M0[r_tot][r_tot];

    const js::Value& raw_Bs = get_or_null(data, "Bs");
    if (!raw_Bs.is_array() || (long)raw_Bs.arr.size() != n_blk) throw ValueError("Bs must have length " + std::to_string(n_blk));
    std::vector<Block> Bs;
    for (long j = 0; j < n_blk; j++) {
        const js::Value& blk_raw = raw_Bs.arr[j];
        if (!blk_raw.is_array() || (long)blk_raw.arr.size() != degs[j] + 1)
            throw ValueError("Bs[" + std::to_string(j) + "] must have length " + std::to_string(degs[j] + 1));
        Block blk;
        for (long k = 0; k <= degs[j]; k++)
            blk.push_back(parse_sym_matrix(blk_raw.arr[k], degs[j] + 1 - k, "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]"));
        Bs.push_back(blk);
    }

    Q claimed_U6 = parse_rat(get_or_null(data, "claimed_U6_bound"), "claimed_U6_bound");
    Q claimed_dens = parse_rat(get_or_null(data, "claimed_density_bound"), "claimed_density_bound");
    {
        const js::Value& raw_claim = get_or_null(data, "claimed_U6_bound");
        if (t_fr / Q(2L) != claimed_U6 || !(raw_claim.is_str() && raw_claim.s == claimed_U6.str()))
            throw ValueError("claimed_U6_bound must be canonical and equal to t/2");
    }

    // Step 1: Exact rational LDL^T PSD checks
    double t_psd = util::now();
    exact_ldlt_psd(M0, "M0");
    for (long k = 1; k <= D; k++) exact_ldlt_psd(As[k], "As[" + std::to_string(k) + "]");
    long nb = 0;
    for (long j = 0; j < n_blk; j++)
        for (long k = 0; k <= degs[j]; k++) {
            exact_ldlt_psd(Bs[j][k], "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]");
            nb++;
        }
    double psd_time = util::now() - t_psd;
    if (verbose) std::printf("[1/5] Exact rational LDL^T PSD PASSED for M0, %ld As, %ld Bs (%.2fs)\n", D, nb, psd_time), std::fflush(stdout);

    std::vector<Poly> H_Bs;
    std::vector<Q> c_Bs;
    for (long j = 0; j < n_blk; j++) {
        auto [Hj, cj] = build_HB_poly_rat(Bs[j], degs[j]);
        H_Bs.push_back(Hj);
        c_Bs.push_back(cj);
    }

    Arb R_sq_arb = frac_to_arb(R_sq_fr);
    Arb R_arb = R_sq_arb.sqrt();

    // Step 2: Condition (D)
    double t_d = util::now();
    js::Value res_D = verify_condition_D(R_arb, shells, d_end_basis, rs, As, z, c_Bs);
    if (hooks.captured) hooks.captured("D", res_D);
    double d_time = util::now() - t_d;
    if (verbose)
        std::printf("[2/5] Condition (D) PASSED (boxes=%lld, max_ub=%s, %.2fs)\n", res_D.at("boxes").as_i64(), py::format_e(res_D.at("max_upper_bound").f, 3).c_str(),
                    d_time),
            std::fflush(stdout);

    // Step 3: Condition (P)
    double t_p = util::now();
    js::Value res_P = verify_condition_P(R_arb, shells, d_end_basis, rs, D, As, H_Bs, hooks.pair_max_depth);
    if (hooks.captured) hooks.captured("P", res_P);
    double p_time = util::now() - t_p;
    if (verbose) std::printf("[3/5] Condition (P) PASSED (total_boxes=%lld, %.2fs)\n", res_P.at("total_boxes").as_i64(), p_time), std::fflush(stdout);

    // Step 4: Condition (T_b)
    double t_t = util::now();
    js::Value res_T = hooks.condition_T ? hooks.condition_T(R_arb, R_sq_arb, shells, degs, Bs) : verify_condition_T(R_arb, R_sq_arb, shells, degs, Bs);
    double t_time = util::now() - t_t;
    if (verbose) {
        std::printf("[4/5] Condition (T) PASSED (total_boxes=%lld, %.2fs)\n", res_T.at("total_boxes").as_i64(), t_time);
        for (const auto& st : res_T.at("shells").arr)
            std::printf("      shell %lld [%s, %s] umax=%s: boxes=%lld, active=%lld\n", st.at("shell_index").as_i64(), st.at("d_lo").s.c_str(),
                        st.at("d_hi").s.c_str(), st.at("umax").s.c_str(), st.at("boxes").as_i64(), st.at("active_pocket_checks").as_i64());
        std::fflush(stdout);
    }

    // Step 5: Exact 200-bit Arb Density Bound
    Arb cell_vol_lb, dens_arb;
    density_check(R_arb, t_fr / Q(2L), claimed_dens, &cell_vol_lb, &dens_arb);

    double total_time = util::now() - t0;
    auto seconds = [](js::Value v, double s) { v.set("seconds", js::Value::real(s)); return v; };
    js::Value receipt = js::Value::object();
    receipt.set("status", js::Value::str("VERIFIED"));
    receipt.set("verifier_version", js::Value::str(VERIFIER_VERSION));
    receipt.set("certificate_path_base", js::Value::str("package"));
    receipt.set("certificate_path", js::Value::str(relpath(cert_file, polylemma::package_root())));
    receipt.set("certificate_sha256", js::Value::str(certificate_sha256));
    receipt.set("certificate_type", data.at("certificate_type"));
    receipt.set("dimension", js::Value::integer(6));
    receipt.set("R_sq", js::Value::str(R_sq_fr.str()));
    js::Value sh = js::Value::array();
    for (const auto& s : shells) sh.push(js::Value::str(s.str()));
    receipt.set("shells", sh);
    receipt.set("d_end_basis", js::Value::str(d_end_basis.str()));
    js::Value dg = js::Value::array();
    for (long d : degs) dg.push(js::Value::integer(d));
    receipt.set("degs", dg);
    receipt.set("D", js::Value::integer(D));
    js::Value rv = js::Value::array();
    for (long r : rs) rv.push(js::Value::integer(r));
    receipt.set("rs", rv);
    receipt.set("exact_U6_bound", js::Value::str((t_fr / Q(2L)).str()));
    receipt.set("exact_U6_float", js::Value::real((t_fr / Q(2L)).to_double()));
    receipt.set("claimed_density_bound", js::Value::str(claimed_dens.str()));
    receipt.set("claimed_density_float", js::Value::real(claimed_dens.to_double()));
    receipt.set("arb_cell_volume_lb", js::Value::str(cell_vol_lb.str()));
    receipt.set("arb_density_enclosure", js::Value::str(dens_arb.str()));
    receipt.set("arb_density_upper_f64", js::Value::real(arb_upper_f64(dens_arb)));
    js::Value checks = js::Value::object();
    js::Value psd = js::Value::object();
    psd.set("passed", js::Value::boolean(true));
    psd.set("seconds", js::Value::real(psd_time));
    checks.set("ldlt_psd", psd);
    checks.set("condition_D", seconds(res_D, d_time));
    checks.set("condition_P", seconds(res_P, p_time));
    checks.set("condition_T", seconds(res_T, t_time));
    receipt.set("checks", checks);
    receipt.set("total_seconds", js::Value::real(total_time));
    if (verbose)
        std::printf("[5/5] VERIFIED! Exact 200-bit Arb density = %s < %s = %s (total %.2fs)\n", dens_arb.str().c_str(), claimed_dens.str().c_str(),
                    py::format_f(claimed_dens.to_double(), 12).c_str(), total_time),
            std::fflush(stdout);

    check_binary64_environment();
    // The wrapper the module installs after loading quadratic_triple.py.
    js::Value ext = triple_geometry_extension();
    ext.set("module_sha256", js::Value::str(quadratic_module_sha256()));
    receipt.set("triple_geometry_extension", ext);
    if (receipt_path) util::write_file(*receipt_path, js::dump_indent2(receipt) + "\n");
    return receipt;
}

}  // namespace d6
