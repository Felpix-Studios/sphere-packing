// C++ port of verify/D5/verify_d5_bonferroni.py; see d5.hpp.
#include "d5.hpp"

#include <flint/fmpz.h>

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <deque>
#include <iostream>
#include <limits>
#include <list>
#include <queue>
#include <regex>
#include <set>
#include <unordered_map>

#include "../common/polylemma.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/quadratic.hpp"
#include "../common/util.hpp"
#include "source_hashes.hpp"

namespace d5 {

using py::ArithmeticError;
using py::ValueError;
constexpr double INF = std::numeric_limits<double>::infinity();

const char* VERIFIER_VERSION = "d5-exact-domains-v2-finite-guards";
inline double pymin(double a, double b) { return b < a ? b : a; }
inline double pymax(double a, double b) { return b > a ? b : a; }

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
static std::string strip(const std::string& s) {
    size_t a = 0, b = s.size();
    auto sp = [](unsigned char c) { return c == ' ' || (c >= 9 && c <= 13) || (c >= 0x1c && c <= 0x1f); };
    while (a < b && sp(s[a])) a++;
    while (b > a && sp(s[b - 1])) b--;
    return s.substr(a, b - a);
}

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

// ---------- Strict Parsing & Exact Rational Utilities ----------

Q parse_rat(const js::Value& val, const std::string& name) {
    if (val.is_bool()) throw ValueError(name + ": boolean is not a valid rational");
    if (val.is_int()) return Q::from_integer_string(val.num);
    static const std::regex RAT("^-?[0-9]+(/[1-9][0-9]*)?$");
    if (!val.is_str() || !std::regex_match(strip(val.s), RAT))
        throw ValueError(name + ": invalid rational string " + js::py_repr(val));
    return Q::parse(strip(val.s));
}

long parse_pos_int(const js::Value& val, const std::string& name, bool allow_zero) {
    if (val.is_bool() || !val.is_int()) throw ValueError(name + ": expected integer, got " + type_name(val));
    long v = val.as_i64();
    if (allow_zero) {
        if (v < 0) throw ValueError(name + ": expected >= 0, got " + std::to_string(v));
    } else {
        if (v <= 0) throw ValueError(name + ": expected > 0, got " + std::to_string(v));
    }
    return v;
}

Matrix parse_sym_matrix(const js::Value& raw, long n, const std::string& name) {
    if (!raw.is_array() || (long)raw.arr.size() != n) throw ValueError(name + ": expected " + std::to_string(n) + " rows");
    Matrix M;
    for (long i = 0; i < n; i++) {
        const js::Value& row = raw.arr[i];
        if (!row.is_array() || (long)row.arr.size() != n)
            throw ValueError(name + "[" + std::to_string(i) + "]: expected " + std::to_string(n) + " entries");
        std::vector<Q> r;
        for (long j = 0; j < n; j++) r.push_back(parse_rat(row.arr[j], name + "[" + std::to_string(i) + "][" + std::to_string(j) + "]"));
        M.push_back(std::move(r));
    }
    for (long i = 0; i < n; i++)
        for (long j = i + 1; j < n; j++)
            if (M[i][j] != M[j][i]) throw ValueError(name + ": asymmetric at (" + std::to_string(i) + "," + std::to_string(j) + ")");
    return M;
}

void exact_ldlt_psd(const Matrix& mat, const std::string& name) {
    size_t n = mat.size();
    std::vector<std::vector<Q>> L(n, std::vector<Q>(n));
    std::vector<Q> D(n);
    for (size_t j = 0; j < n; j++) {
        Q acc(0L);
        for (size_t k = 0; k < j; k++) acc += L[j][k] * L[j][k] * D[k];
        Q s = mat[j][j] - acc;
        if (s < Q(0L)) throw ValueError(name + ": failed exact LDL^T PSD at pivot " + std::to_string(j) + " (s=" + py::format_e(s.to_double(), 3) + ")");
        D[j] = s;
        L[j][j] = Q(1L);
        for (size_t i = j + 1; i < n; i++) {
            Q a2(0L);
            for (size_t k = 0; k < j; k++) a2 += L[i][k] * L[j][k] * D[k];
            Q rem = mat[i][j] - a2;
            if (s.is_zero()) {
                if (!rem.is_zero()) throw ValueError(name + ": failed exact LDL^T zero-pivot column at (" + std::to_string(i) + "," + std::to_string(j) + ")");
                L[i][j] = Q(0L);
            } else {
                L[i][j] = rem / s;
            }
        }
    }
}

Arb frac_to_arb(const Q& f) { return Arb::frac(f); }

static double arb_endpoint_to_f64(const Arb& x, bool upper) {
    if (!x.is_finite()) throw ArithmeticError("nonfinite Arb enclosure");
    Arb endpoint = upper ? x.upper() : x.lower();
    double direction = upper ? INF : -INF;
    double value = endpoint.mid().to_double();
    if (!std::isfinite(value)) throw ArithmeticError("nonfinite binary64 enclosure");
    for (int it = 0; it < 16; it++) {
        Arb singleton = Arb::from_double(value);
        if (upper ? (singleton >= x) : (singleton <= x)) return value;
        value = py::nextafter(value, direction);
        if (!std::isfinite(value)) throw ArithmeticError("nonfinite rounded Arb endpoint");
    }
    throw ArithmeticError("Arb endpoint did not reach an outward binary64 bound");
}
double arb_upper_f64(const Arb& x) { return arb_endpoint_to_f64(x, true); }
double arb_lower_f64(const Arb& x) { return arb_endpoint_to_f64(x, false); }

double directed_float(const Q& value, bool upper) {
    double result = value.to_double();
    if (!std::isfinite(result)) throw ArithmeticError("nonfinite binary64 endpoint");
    if (upper ? py::gt(value, result) : py::lt(value, result)) {
        result = py::nextafter(result, upper ? INF : -INF);
        if (!std::isfinite(result)) throw ArithmeticError("nonfinite rounded rational endpoint");
    }
    return result;
}

std::pair<double, Q> clip_length(const Q& lo, const Q& hi, const Q& cut, bool right) {
    if (!(lo < cut && cut < hi)) throw ValueError("clip must be strictly interior");
    double length = directed_float(((right ? (cut - lo) : (hi - cut)) / (hi - lo)), true);
    Q width = Q::from_double(length) * (hi - lo);
    Q endpoint = right ? lo + width : hi - width;
    bool ok = right ? (cut <= endpoint && endpoint <= hi) : (lo <= endpoint && endpoint <= cut);
    if (!ok) throw ArithmeticError("clip lost requested endpoint");
    return {length, endpoint};
}

static double directed_sum(std::initializer_list<double> values, double direction) {
    double total = 0.0;
    for (double value : values) {
        double raw = total + value;
        if (!std::isfinite(raw)) throw ArithmeticError("nonfinite raw sum");
        total = py::nextafter(raw, direction);
        if (!std::isfinite(total)) throw ArithmeticError("nonfinite rounded sum");
    }
    return total;
}
double outward_upper_sum(std::initializer_list<double> v) { return directed_sum(v, INF); }
double outward_lower_sum(std::initializer_list<double> v) { return directed_sum(v, -INF); }
double outward_upper_difference(double left, double right) { return outward_upper_sum({left, -right}); }
double outward_lower_difference(double left, double right) { return outward_lower_sum({left, -right}); }

// ---------- Runtime binary64 environment ----------
// volatile module variables: no expression below is constant-folded.
static volatile double RT_ONE = 1.0;
static volatile double RT_H = 0x1p-53;
static volatile double RT_H3 = 3.0 * 0x1p-53;
static volatile double RT_HP = 0x1p-53 + 0x1p-105;
static volatile double RT_ONE_2U = 0x1p-52 + 1.0;
static volatile double RT_ONE_4U = 0x1p-51 + 1.0;
static volatile double RT_TINY = 0x1p-1022;
static volatile double RT_DEN = 0x1p-1074;
static volatile double RT_UP = 0x1p100;
static volatile double RT_TINY_HALF_UP = 0x1p-923;
static volatile double RT_DEN_UP = 0x1p-974;
static volatile double RT_HALF = 0.5;

bool runtime_rounding_ok() {
    double one = RT_ONE, h = RT_H, h3 = RT_H3, hp = RT_HP;
    return (one + h == RT_ONE) && (one + h3 == RT_ONE_4U) && (-one - h == -RT_ONE) && (one + hp == RT_ONE_2U)
           && ((RT_TINY * RT_HALF) * RT_UP == RT_TINY_HALF_UP) && (RT_DEN * RT_UP == RT_DEN_UP);
}

void require_runtime_rounding() {
    if (!runtime_rounding_ok()) throw ValueError("binary64 round-to-nearest-even with gradual underflow is not in effect");
}

// The array forms of the same tests, as loops the compiler may vectorize.
__attribute__((noinline)) static bool array_checks() {
    const int n = 67;
    const double v_one = RT_ONE, v_h = RT_H, v_h3 = RT_H3, v_hp = RT_HP, v_tiny = RT_TINY, v_den = RT_DEN;
    std::vector<double> one(n, v_one), h(n, v_h), h3(n, v_h3), hp(n, v_hp), tiny(n, v_tiny), den(n, v_den);
    const double v_onep = RT_ONE + RT_H * 2;
    std::vector<double> p9(n, 0.9), onep(n, v_onep), p1(n, 0.1);
    double half = RT_HALF, up = RT_UP;
    volatile double s9 = 0.9, s1 = 0.1, sop = RT_ONE + RT_H * 2;
    double scalar = s9 * sop + s1;
    bool ok = true;
    for (int i = 0; i < n; i++) ok &= (one[i] + h[i] == RT_ONE);
    for (int i = 0; i < n; i++) ok &= (one[i] + h3[i] == RT_ONE_4U);
    for (int i = 0; i < n; i++) ok &= (-one[i] - h[i] == -RT_ONE);
    for (int i = 0; i < n; i++) ok &= (one[i] + hp[i] == RT_ONE_2U);
    for (int i = 0; i < n; i++) ok &= (half * (one[i] + h[i]) == 0.5);
    for (int i = 0; i < n; i++) ok &= ((tiny[i] * half) * up == RT_TINY_HALF_UP);
    for (int i = 0; i < n; i++) ok &= (den[i] * up == RT_DEN_UP);
    for (int i = 0; i < n; i++) ok &= (p9[i] * onep[i] + p1[i] * one[i] == scalar);
    return ok;
}

void check_runtime_binary64_arrays() {
    require_runtime_rounding();
    if (!array_checks()) throw ValueError("NumPy binary64 arrays do not round to nearest-even with gradual underflow");
}

void require_finite_tensor(const T3& B, double err) {
    require_runtime_rounding();
    bool ok = std::isfinite(err) && err >= 0;
    for (double x : B.a) ok = ok && std::isfinite(x);
    if (!ok) throw ArithmeticError("invalid Bernstein coefficients or error radius");
}

static double tensor_max(const T3& B) {
    double m = B.a[0];
    for (double x : B.a) if (x > m) m = x;
    return m;
}

double coefficient_upper(const T3& B, double err) {
    require_finite_tensor(B, err);
    return outward_upper_sum({tensor_max(B), err});
}

double coefficient_lower(double value, double err) {
    if (!(std::isfinite(err) && err >= 0)) throw ArithmeticError("invalid Bernstein error radius");
    return outward_lower_difference(value, err);
}

Arb arb_box(double lo, double hi) {
    if (!(std::isfinite(lo) && std::isfinite(hi) && lo <= hi)) throw ArithmeticError("invalid geometric box endpoints");
    return Arb::from_double(lo).union_(Arb::from_double(hi));
}

// ---------- Exact Rational Polynomials ----------

Poly poly_add(const Poly& a, const Poly& b) {
    size_t n = std::max(a.size(), b.size());
    Poly out(n, Q(0L));
    for (size_t i = 0; i < a.size(); i++) out[i] += a[i];
    for (size_t i = 0; i < b.size(); i++) out[i] += b[i];
    return out;
}

Poly poly_mul(const Poly& a, const Poly& b) {
    if (a.empty() || b.empty()) return Poly{Q(0L)};
    Poly out(a.size() + b.size() - 1, Q(0L));
    for (size_t i = 0; i < a.size(); i++) {
        if (a[i].is_zero()) continue;
        for (size_t j = 0; j < b.size(); j++)
            if (!b[j].is_zero()) out[i + j] += a[i] * b[j];
    }
    return out;
}

Poly poly_scale(const Poly& a, const Q& c) {
    Poly out;
    for (const auto& x : a) out.push_back(x * c);
    return out;
}

Poly poly_compose_affine(const Poly& p, const Q& alpha, const Q& beta) {
    Poly res{Q(0L)};
    Poly lin{beta, alpha};
    Poly pow_lin{Q(1L)};
    for (const auto& coeff : p) {
        if (!coeff.is_zero()) res = poly_add(res, poly_scale(pow_lin, coeff));
        pow_lin = poly_mul(pow_lin, lin);
    }
    return res;
}

std::vector<Poly> legendre_polys_rat(long max_deg) {
    std::vector<Poly> L{Poly{Q(1L)}};
    if (max_deg >= 1) L.push_back(Poly{Q(0L), Q(1L)});
    for (long n = 1; n < max_deg; n++) {
        Poly t1 = poly_mul(Poly{Q(0L), Q(2 * n + 1, n + 1)}, L[n]);
        Poly t2 = poly_scale(L[n - 1], Q(-n, n + 1));
        L.push_back(poly_add(t1, t2));
    }
    return L;
}

std::vector<Poly> gegenbauer_5d_rat(long D) {
    Q lam(3L, 2L);
    std::vector<Poly> C{Poly{Q(1L)}};
    if (D >= 1) C.push_back(Poly{Q(0L), Q(2L) * lam});
    for (long k = 2; k <= D; k++) {
        Poly t1 = poly_mul(Poly{Q(0L), Q(2L, k) * (Q(k) + lam - Q(1L))}, C[k - 1]);
        Poly t2 = poly_scale(C[k - 2], -((Q(k) + Q(2L) * lam - Q(2L)) / Q(k)));
        C.push_back(poly_add(t1, t2));
    }
    std::vector<Poly> P;
    for (long k = 0; k <= D; k++) {
        Q norm((k + 1) * (k + 2), 2L);
        P.push_back(poly_scale(C[k], Q(1L) / norm));
    }
    return P;
}

using Key3 = std::array<long, 3>;
using Dict3 = std::map<Key3, Q>;  // exact values: summation order does not change results

static Dict3 build_Q_k_3d_rat(long k) {
    auto mul_3d = [](const Dict3& A, const Dict3& B) {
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
        Dict3 nz;
        for (auto& [kk, vv] : out) if (!vv.is_zero()) nz.emplace(kk, vv);
        return nz;
    };
    auto add_3d = [](const Dict3& A, const Dict3& B, const Q& scale) {
        Dict3 out = A;
        for (const auto& [kk, vv] : B) {
            auto it = out.find(kk);
            if (it == out.end()) out.emplace(kk, scale * vv);
            else it->second += scale * vv;
        }
        Dict3 nz;
        for (auto& [kk, vv] : out) if (!vv.is_zero()) nz.emplace(kk, vv);
        return nz;
    };
    if (k == 0) return Dict3{{{0, 0, 0}, Q(1L)}};
    Dict3 two_z{{{0, 0, 1}, Q(2L)}, {{1, 1, 0}, Q(-2L)}};
    Dict3 s_poly{{{0, 0, 0}, Q(1L)}, {{2, 0, 0}, Q(-1L)}, {{0, 2, 0}, Q(-1L)}, {{2, 2, 0}, Q(1L)}};
    Dict3 R0{{{0, 0, 0}, Q(1L)}};
    Dict3 R1 = two_z;
    if (k == 1) {
        Dict3 out;
        for (auto& [kk, vv] : R1) out.emplace(kk, vv / Q(2L));
        return out;
    }
    for (long j = 2; j <= k; j++) {
        Dict3 R2 = add_3d(mul_3d(two_z, R1), mul_3d(s_poly, R0), Q(-1L));
        R0 = R1;
        R1 = R2;
    }
    Dict3 out;
    for (auto& [kk, vv] : R1) out.emplace(kk, vv / Q(k + 1));
    return out;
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
        Dict3 Qk = build_Q_k_3d_rat(k);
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
                    "Unexpected degree (" + std::to_string(e[0]) + "," + std::to_string(e[1]) + "," + std::to_string(e[2]) + ") > " + std::to_string(deg));
        Q v6 = val / Q(6L);
        for (const auto& p : perms) C(e[p[0]], e[p[1]], e[p[2]]) += v6;
    }
    return C;
}

std::pair<Poly, Q> build_HB_poly_rat(const Block& blk, long deg) {
    std::vector<Poly> L = legendre_polys_rat(deg);
    const Matrix& F0 = blk[0];
    Q sum0(0L);
    for (long i = 0; i <= deg; i++)
        for (long j = 0; j <= deg; j++) sum0 += F0[i][j];
    Q c_B = sum0 / Q(6L);
    Poly H{Q(0L)};
    for (long i = 0; i <= deg; i++) {
        Q row_sum(0L);
        for (long j = 0; j <= deg; j++) row_sum += F0[i][j];
        if (!row_sum.is_zero()) H = poly_add(H, poly_scale(L[i], row_sum * Q(2L, 3L)));
    }
    Poly one_minus_u2{Q(1L), Q(0L), Q(-1L)};
    Poly pow_omu2{Q(1L)};
    for (long k = 0; k <= deg; k++) {
        const Matrix& Fk = blk[k];
        long mk = deg + 1 - k;
        Poly qk{Q(0L)};
        for (long i = 0; i < mk; i++)
            for (long j = 0; j < mk; j++)
                if (!Fk[i][j].is_zero()) qk = poly_add(qk, poly_scale(poly_mul(L[i], L[j]), Fk[i][j]));
        Poly term = poly_scale(poly_mul(qk, pow_omu2), Q(1L, 3L));
        H = poly_add(H, term);
        pow_omu2 = poly_mul(pow_omu2, one_minus_u2);
    }
    return {H, c_B};
}

// ---------- Monomial -> Bernstein and outward de Casteljau ----------

static std::vector<std::vector<Arb>> binomials(long deg) {
    std::vector<std::vector<Arb>> b(deg + 1);
    for (long n = 0; n <= deg; n++) {
        b[n].resize(n + 1);
        fmpz_t coefficient;
        fmpz_init(coefficient);
        for (long r = 0; r <= n; r++) {
            fmpz_bin_uiui(coefficient, n, r);
            arb_set_fmpz(b[n][r].v, coefficient);
        }
        fmpz_clear(coefficient);
    }
    return b;
}

std::vector<std::vector<Arb>> power_to_bernstein_matrix_arb(long deg, const Arb& lo, const Arb& hi) {
    constexpr long max_basis_degree = 40;
    constexpr long max_product_degree = 2 * max_basis_degree;
    if (deg < 0 || deg > max_product_degree) throw ValueError("unsupported Bernstein conversion degree");
    Arb d = hi - lo;
    auto binom = binomials(deg);
    std::vector<Arb> lo_power, width_power;
    for (long exponent = 0; exponent <= deg; ++exponent) {
        lo_power.push_back(py::pow(lo, exponent));
        width_power.push_back(py::pow(d, exponent));
    }
    std::vector<std::vector<Arb>> M(deg + 1, std::vector<Arb>(deg + 1, Arb(0L)));
    Arb term;
    for (long k = 0; k <= deg; k++)
        for (long m = 0; m <= k; m++) {
            Arb a_m = binom[k][m] * lo_power[k - m] * width_power[m];
            const Arb& denom = binom[deg][m];
            for (long i = m; i <= deg; i++) {
                arb_mul(term.v, a_m.v, binom[i][m].v, py::ctx.prec);
                arb_div(term.v, term.v, denom.v, py::ctx.prec);
                arb_add(M[i][k].v, M[i][k].v, term.v, py::ctx.prec);
            }
        }
    return M;
}

std::pair<T3, double> tensor3_monomial_to_bernstein_f64_with_err(const QT3& C, const Arb& lo0, const Arb& hi0, const Arb& lo1,
                                                                  const Arb& hi1, const Arb& lo2, const Arb& hi2) {
    int d0 = C.n[0] - 1, d1 = C.n[1] - 1, d2 = C.n[2] - 1;
    auto M0 = power_to_bernstein_matrix_arb(d0, lo0, hi0);
    auto M1 = power_to_bernstein_matrix_arb(d1, lo1, hi1);
    auto M2 = power_to_bernstein_matrix_arb(d2, lo2, hi2);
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
                if (!std::isfinite(fval)) throw ArithmeticError("nonfinite Bernstein root coefficient");
                B(b0, b1, b2) = fval;
                Arb diff = abs(s - Arb::from_double(fval));
                double e = arb_upper_f64(diff);
                if (e > max_err) max_err = e;
            }
    return {B, max_err};
}

static double max_abs(const T3& B) {
    double m = std::fabs(B.a[0]);
    for (double x : B.a) { double y = std::fabs(x); if (y > m) m = y; }
    return m;
}

static void require_finite_result(const std::vector<double>& v, const char* what) {
    for (double x : v)
        if (!std::isfinite(x)) throw py::FloatingPointError(std::string("overflow encountered in ") + what);
}

Split split_bernstein_axis_f64(const T3& B, double err, int axis) {
    require_finite_tensor(B, err);
    int d = B.n[axis] - 1;
    if (d > 65536) throw ValueError("degree beyond the coefficient error bound");
    if (d == 0) return Split{B, B, err};
    double mx = outward_upper_sum({max_abs(B), err});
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
        require_finite_result(work, "add");
    }
    require_finite_result(left.a, "add");
    require_finite_result(right.a, "add");
    double step_err = outward_upper_sum({(4.0 * d) * 0x1p-52 * mx, (double)(8 * d) * py::ulp(0.0)});
    double err_new = outward_upper_sum({err, step_err});
    return Split{left, right, err_new};
}

std::pair<T3, double> clip_bernstein_right_f64(const T3& B, double err, int axis, double t) {
    if (!(0.0 < t && t <= 1.0)) throw ValueError("clip parameter must lie in (0,1], got " + py::float_repr(t));
    require_finite_tensor(B, err);
    if (t == 1.0) return {B, err};
    int d = B.n[axis] - 1;
    if (d > 65536) throw ValueError("degree beyond the coefficient error bound");
    if (d == 0) return {B, err};
    double mx = outward_upper_sum({max_abs(B), err});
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
        require_finite_result(work, "add");
    }
    require_finite_result(out.a, "add");
    double step_err = outward_upper_sum({(8.0 * d) * 0x1p-52 * mx, (double)(8 * d) * py::ulp(0.0)});
    double err_new = outward_upper_sum({err, step_err});
    return {out, err_new};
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

std::pair<T3, double> clip_bernstein_left_by_len_f64(const T3& B, double err, int axis, double len_clip) {
    if (len_clip == 1.0) return {B, err};
    auto [clip, err_new] = clip_bernstein_right_f64(flip(B, axis), err, axis, len_clip);
    return {flip(clip, axis), err_new};
}

// ---------- Exact 200-Bit Arb D5 Geometry ----------

Arb V5_arb(const Arb& R) {
    Arb pi = Arb::pi();
    return (Arb(8L) * pi * pi / Arb(15L)) * py::pow(R, 5L);
}

std::vector<Arb> S5_poly_coeffs_arb(const Arb& R) {
    Arb pi2 = py::pow(Arb::pi(), 2L);
    return {pi2 * Arb(4L) / Arb(15L) * py::pow(R, 5L), -pi2 / Arb(4L) * py::pow(R, 4L), Arb(0L),
            pi2 / Arb(24L) * py::pow(R, 2L), Arb(0L), -pi2 / Arb(320L)};
}

Arb G5_arb(const Arb& h, const Arb& x, const Arb& R) {
    Arb r2 = R * R, h2 = h * h, c = x.cos(), s = x.sin();
    Arb sec2 = Arb(1L) / (c * c);
    Arb w = r2 - h2 * sec2;
    if (!(w > 0L)) throw ValueError("G5_arb: undecided or nonpositive interior radicand");
    Arb sw = w.sqrt(), t = s / c;
    return (py::pow(R, 5L) * Arb::atan2(R * s, c * sw)
            - (h * (Arb(15L) * r2 * r2 - Arb(10L) * r2 * h2 + Arb(3L) * h2 * h2) / Arb(8L)) * Arb::atan2(h * t, sw)
            - (h2 * t * sw / Arb(8L)) * (Arb(9L) * r2 - Arb(3L) * h2 - Arb(2L) * h2 * sec2));
}

static Arb G5_endpoint_arb(const Arb& h, long sgn, const Arb& R) {
    Arb r2 = R * R, h2 = h * h;
    return Arb(sgn) * (Arb::pi() / 2L) * (py::pow(R, 5L) - h * (Arb(15L) * r2 * r2 - Arb(10L) * r2 * h2 + Arb(3L) * h2 * h2) / Arb(8L));
}

static Arb H5_arb(const Arb& h, const Arb& x, const Arb& R) {
    Arb r2 = R * R, h2 = h * h, c = x.cos(), s = x.sin();
    Arb sec2 = Arb(1L) / (c * c);
    Arb w = r2 - h2 * sec2;
    if (!(w > 0L)) throw ValueError("H5_arb: w non-positive");
    Arb sw = w.sqrt(), t = s / c;
    return ((Arb(3L) * py::pow(r2 - h2, 2L) / (Arb(8L) * h)) * Arb::atan2(h * t, sw)
            + (t * sw / Arb(8L)) * (Arb(5L) * r2 - Arb(3L) * h2 - Arb(2L) * h2 * sec2));
}

static Arb H5_endpoint_arb(const Arb& h, long sgn, const Arb& R) {
    Arb r2 = R * R, h2 = h * h;
    return Arb(sgn) * Arb(3L) * Arb::pi() * (py::pow(r2 - h2, 2L)) / (Arb(16L) * h);
}

static Arb S5_at(const Arb& dm, const Arb& R) {
    auto coeffs = S5_poly_coeffs_arb(R);
    Arb res(0L), p(1L);
    for (const auto& c : coeffs) {
        res = res + c * p;
        p = p * dm;
    }
    return res;
}

Arb Pi5_2_arb_point(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R) {
    Arb h1 = d1 / 2L, h2 = d2 / 2L;
    if (h1 >= R || h2 >= R) return Arb(0L);
    if (!(h1 < R && h2 < R)) throw ValueError("undecided cap height");
    if (u == Arb(-1L)) return Arb(0L);
    if (u == Arb(1L)) {
        if (!(d1 >= d2 || d2 >= d1)) throw ValueError("undecided parallel heights");
        const Arb& dm = d1 >= d2 ? d1 : d2;
        return S5_at(dm, R);
    }
    if (!(-1L < u && u < 1L)) throw ValueError("undecided angle");
    Arb a1 = (h1 / R).acos(), a2 = (h2 / R).acos(), gamma = u.acos();
    if (gamma >= a1 + a2) return Arb(0L);
    if (!(gamma < a1 + a2)) throw ValueError("undecided overlap");
    bool use_L_a1 = (-a1) >= (gamma - a2);
    bool use_L_a2 = (gamma - a2) >= (-a1);
    bool use_U_a1 = a1 <= (gamma + a2);
    bool use_U_a2 = (gamma + a2) <= a1;
    if (!(use_L_a1 || use_L_a2) || !(use_U_a1 || use_U_a2)) throw ValueError("Ambiguous L/U branch in Pi5_2_arb_point");
    Arb L = use_L_a1 ? -a1 : (gamma - a2);
    Arb U = use_U_a1 ? a1 : (gamma + a2);
    if (L >= U) return Arb(0L);
    Arb sg = gamma.sin();
    Arb pc = Arb::atan2(h2 - h1 * u, h1 * sg);
    Arb pref = Arb(4L) * Arb::pi() / Arb(15L);
    if (pc <= L) {
        Arb g_U = use_U_a1 ? G5_endpoint_arb(h1, +1, R) : G5_arb(h1, U, R);
        Arb g_L = use_L_a1 ? G5_endpoint_arb(h1, -1, R) : G5_arb(h1, L, R);
        return pref * (g_U - g_L);
    }
    if (pc >= U) {
        Arb g_U = use_U_a2 ? G5_endpoint_arb(h2, +1, R) : G5_arb(h2, U - gamma, R);
        Arb g_L = use_L_a2 ? G5_endpoint_arb(h2, -1, R) : G5_arb(h2, L - gamma, R);
        return pref * (g_U - g_L);
    }
    if (!(L < pc && pc < U)) throw ValueError("undecided interior split");
    Arb g2_pc = G5_arb(h2, pc - gamma, R);
    Arb g2_L = use_L_a2 ? G5_endpoint_arb(h2, -1, R) : G5_arb(h2, L - gamma, R);
    Arb g1_U = use_U_a1 ? G5_endpoint_arb(h1, +1, R) : G5_arb(h1, U, R);
    Arb g1_pc = G5_arb(h1, pc, R);
    return pref * (g2_pc - g2_L + g1_U - g1_pc);
}

std::optional<std::array<Arb, 3>> Pi5_2_grad_arb_box(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R) {
    Arb h1 = d1 / 2L, h2 = d2 / 2L;
    if (!(h1 < R && h2 < R && u > Arb(-1L) && u < Arb(1L))) return std::nullopt;
    Arb a1 = (h1 / R).acos(), a2 = (h2 / R).acos(), gamma = u.acos();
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
    try {
        Arb du = (Arb(4L) * Arb::pi() / (Arb(15L) * sg)) * py::pow(rem, Arb(5L) / Arb(2L));
        Arb h1_U = U_is_a1 ? H5_endpoint_arb(h1, +1, R) : H5_arb(h1, U, R);
        Arb h1_pc = H5_arb(h1, pc, R);
        Arb dd1 = -(Arb(2L) * Arb::pi() / Arb(3L)) * h1 * (h1_U - h1_pc);
        Arb h2_pc = H5_arb(h2, pc - gamma, R);
        Arb h2_L = L_is_a2 ? H5_endpoint_arb(h2, -1, R) : H5_arb(h2, L - gamma, R);
        Arb dd2 = -(Arb(2L) * Arb::pi() / Arb(3L)) * h2 * (h2_pc - h2_L);
        return std::array<Arb, 3>{dd1, dd2, du};
    } catch (const ValueError&) {
        return std::nullopt;
    }
}

double Pi5_2_lower_corner_f64(double d1_hi, double d2_hi, double u_lo, const Arb& R) {
    Arb val;
    try {
        val = Pi5_2_arb_point(Arb::from_double(d1_hi), Arb::from_double(d2_hi), Arb::from_double(u_lo), R);
    } catch (const ValueError&) {
        return 0.0;
    }
    return pymax(0.0, arb_lower_f64(val));  // ArithmeticError propagates, as in Python
}

double Pi5_2_upper_corner_f64_original(double d1_lo, double d2_lo, double u_hi, const Arb& R) {
    Arb val;
    bool fallback = false;
    try {
        val = Pi5_2_arb_point(Arb::from_double(d1_lo), Arb::from_double(d2_lo), Arb::from_double(u_hi), R);
    } catch (const ValueError&) {
        fallback = true;
    }
    if (!fallback) {
        // In Python the conversion is inside the try, but arb_upper_f64 raises only
        // ArithmeticError, which the `except ValueError` does not catch either way.
        return pymax(0.0, arb_upper_f64(val));
    }
    Arb dm = Arb::from_double(pymax(d1_lo, d2_lo));
    return pymax(0.0, arb_upper_f64(S5_at(dm, R)));
}

// ---- exact LRU memo of the pair cap (ExactMemoizer)
namespace {
struct Memo {
    bool enabled = false;
    const Arb* radius = nullptr;
    long limit = 65536;
    long precision = 0;
    MemoStats stats;
    std::list<std::pair<std::array<uint64_t, 3>, double>> order;  // front = oldest
    std::map<std::array<uint64_t, 3>, std::list<std::pair<std::array<uint64_t, 3>, double>>::iterator> where;
};
Memo g_memo;
std::array<uint64_t, 3> bits3(double a, double b, double c) {
    std::array<uint64_t, 3> k;
    std::memcpy(&k[0], &a, 8);
    std::memcpy(&k[1], &b, 8);
    std::memcpy(&k[2], &c, 8);
    return k;
}
}  // namespace

void set_pair_cap_memo(bool enabled, const Arb* radius, long limit) {
    g_memo = Memo();
    g_memo.enabled = enabled;
    g_memo.radius = radius;
    g_memo.limit = limit;
    g_memo.precision = py::ctx.prec;
    g_memo.stats.maximum_entries = limit;
    g_memo.stats.precision = py::ctx.prec;
}

MemoStats pair_cap_memo_stats() {
    MemoStats s = g_memo.stats;
    s.final_entries = (long)g_memo.order.size();
    return s;
}

double Pi5_2_upper_corner_f64(double d1, double d2, double u, const Arb& R) {
    if (!g_memo.enabled) return Pi5_2_upper_corner_f64_original(d1, d2, u, R);
    Memo& m = g_memo;
    m.stats.calls++;
    // `radius is not self.radius`: the identity of the captured ball object.
    if (&R != m.radius || py::ctx.prec != m.precision || !std::isfinite(d1) || !std::isfinite(d2) || !std::isfinite(u)) {
        m.stats.bypasses++;
        return Pi5_2_upper_corner_f64_original(d1, d2, u, R);
    }
    auto key = bits3(d1, d2, u);
    auto it = m.where.find(key);
    if (it != m.where.end()) {
        m.stats.hits++;
        double value = it->second->second;
        m.order.erase(it->second);
        m.order.push_back({key, value});
        m.where[key] = std::prev(m.order.end());
        return value;
    }
    m.stats.misses++;
    double value = Pi5_2_upper_corner_f64_original(d1, d2, u, R);
    m.order.push_back({key, value});
    m.where[key] = std::prev(m.order.end());
    if ((long)m.order.size() > m.limit) {
        m.where.erase(m.order.front().first);
        m.order.pop_front();
        m.stats.evictions++;
    }
    return value;
}

// ---------- Condition (D) ----------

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
    auto S5 = S5_poly_coeffs_arb(R);
    double max_ub_all = -INF;
    long total_boxes = 0, offset = 0;
    for (long seg = 0; seg <= n_blk; seg++) {
        long rk = rs[seg];
        const Q& a_fr = anchors[seg];
        const Q& b_basis_fr = anchors[seg + 1];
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
        long deg_d = std::max((long)S5.size() - 1, (long)rat_poly.size() - 1);
        std::vector<Arb> coeffs(deg_d + 1, Arb(0L));
        for (size_t k = 0; k < S5.size(); k++) coeffs[k] = coeffs[k] + S5[k];
        for (size_t k = 0; k < rat_poly.size(); k++) coeffs[k] = coeffs[k] + frac_to_arb(rat_poly[k]);
        struct Item { Q lo, hi; long depth; };
        std::vector<Item> stack;
        stack.push_back({a_fr, seg < n_blk ? b_basis_fr : Q::from_double(arb_upper_f64(b_phys_arb)), 0});
        double seg_max = -INF;
        while (!stack.empty()) {
            Item it = stack.back();
            stack.pop_back();
            total_boxes++;
            auto M = power_to_bernstein_matrix_arb(deg_d, frac_to_arb(it.lo), frac_to_arb(it.hi));
            double ub = 0;
            for (long i = 0; i <= deg_d; i++) {
                Arb s(0L);
                for (long k = 0; k <= deg_d; k++) s = s + M[i][k] * coeffs[k];
                double u = arb_upper_f64(s);
                ub = i == 0 ? u : pymax(ub, u);
            }
            if (ub < 0.0) {
                if (ub > seg_max) seg_max = ub;
                continue;
            }
            if (it.depth >= 30)
                throw ValueError("Condition (D) FAILED on segment " + std::to_string(seg) + " [" + py::format_f(it.lo.to_double(), 6) + ", " +
                                 py::format_f(it.hi.to_double(), 6) + "]: ub=" + py::format_e(ub, 3));
            Q mid = (it.lo + it.hi) / Q(2L);
            stack.push_back({it.lo, mid, it.depth + 1});
            stack.push_back({mid, it.hi, it.depth + 1});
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

// ---------- Condition (P) ----------

std::vector<Witness> coverage_witnesses() {
    Q first = Q::parse("2982629391240733155637613266656851899973631/1393796574908163946345982392040522594123776");
    Q second = Q::parse("2982677030772102087064810542788404368637951/1393796574908163946345982392040522594123776");
    Q cosine = Q::parse(
        "2499724909976565434162650205973360827213277171771134811792889927107927415448240171856815695170735540911461490622698378361358431635819881/"
        "4437961507532097386428614960881646550038496177195574988151421306826875920410453455631786371113592303127455455033219839047117170381160448");
    return {Witness{first, second, cosine}, Witness{second, first, cosine}};
}

double mvt_upper(const T3& tensor, double error, const std::array<std::pair<Q, Q>, 3>& bounds, const std::array<Arb, 3>& gradient,
                        const Arb& center_value) {
    if (tensor.min_shape() < 2) throw ValueError("MVT requires positive degree on every axis");
    require_finite_tensor(tensor, error);
    T3 adjusted = tensor;
    for (int axis = 0; axis < 3; axis++) {
        const Q& lo = bounds[axis].first;
        const Q& hi = bounds[axis].second;
        int degree = tensor.n[axis] - 1;
        Arb scale = gradient[axis] * frac_to_arb(hi - lo) / (long)(2 * degree);
        std::vector<double> offsets;
        for (int index = 0; index <= degree; index++) offsets.push_back(arb_lower_f64(scale * (long)(2 * index - degree)));
        for (int i = 0; i < adjusted.n[0]; i++)
            for (int j = 0; j < adjusted.n[1]; j++)
                for (int k = 0; k < adjusted.n[2]; k++) {
                    int idx[3] = {i, j, k};
                    double diff = adjusted(i, j, k) - offsets[idx[axis]];
                    if (!std::isfinite(diff)) throw py::FloatingPointError("overflow encountered in subtract");
                    adjusted(i, j, k) = py::nextafter(diff, INF);
                }
    }
    return outward_upper_sum({coefficient_upper(adjusted, error), -arb_lower_f64(center_value)});
}

js::Value verify_condition_P(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs, long D,
                             const std::vector<Matrix>& As, const std::vector<Poly>& H_Bs, const std::vector<Witness>& witnesses,
                             int pair_max_depth) {
    long n_blk = (long)shells.size();
    std::vector<Q> anchors{Q(2L)};
    for (const auto& s : shells) anchors.push_back(s);
    anchors.push_back(d_end_basis);
    std::vector<Witness> pending = witnesses;
    auto P5 = gegenbauer_5d_rat(D);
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
            QT3 C(d_deg1 + 1, d_deg2 + 1, deg_u + 1);
            for (auto& x : C.a) x = Q(0L);
            long off1 = offsets[s1], off2 = offsets[s2];
            const auto &p1_list = seg_polys[s1], &p2_list = seg_polys[s2];
            for (long k = 0; k <= D; k++) {
                const Matrix& Ak = As[k];
                const Poly& Pk = P5[k];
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
                            if (!Qm[ia][ib].is_zero()) C(ia, ib, iu) += Qm[ia][ib] * Pk[iu];
                }
            }
            for (size_t iu = 0; iu < H_active.size(); iu++)
                if (!H_active[iu].is_zero()) C(0, 0, iu) += H_active[iu];

            Q two_r = Q::from_double(arb_upper_f64(2L * R));
            Q outer = two_r < d_end_basis ? two_r : d_end_basis;  // min(d_end_basis, ...): first minimum
            if (outer * outer >= Q(8L)) throw ValueError("cannot use monotonicity beyond 2sqrt(2)");
            Q d1_lo0 = anchors[s1], d1_hi0 = anchors[s1 + 1] < outer ? anchors[s1 + 1] : outer;
            Q d2_lo0 = anchors[s2], d2_hi0 = anchors[s2 + 1] < outer ? anchors[s2 + 1] : outer;
            Q cosine_hi = (d1_hi0 * d1_hi0 + d2_hi0 * d2_hi0 - Q(4L)) / (Q(2L) * d1_hi0 * d2_hi0);
            auto [B_root, err_root] = tensor3_monomial_to_bernstein_f64_with_err(C, frac_to_arb(d1_lo0), frac_to_arb(d1_hi0), frac_to_arb(d2_lo0),
                                                                                 frac_to_arb(d2_hi0), frac_to_arb(Q(-1L)), frac_to_arb(cosine_hi));
            struct Box { Q d1a, d1b, d2a, d2b, ua, ub; T3 B; double err; long depth; };
            std::vector<Box> stack;
            stack.push_back({d1_lo0, d1_hi0, d2_lo0, d2_hi0, Q(-1L), cosine_hi, B_root, err_root, 0});
            long rect_boxes = 0;
            double rect_max_ub = -INF;
            auto drop_covered = [&](const Box& b) {
                if (!pending.empty() && s1 == 0 && s2 == 0) {
                    std::vector<Witness> keep;
                    for (const auto& p : pending)
                        if (!(b.d1a <= p.d1 && p.d1 <= b.d1b && b.d2a <= p.d2 && p.d2 <= b.d2b && b.ua <= p.u && p.u <= b.ub)) keep.push_back(p);
                    pending = keep;
                }
            };
            while (!stack.empty()) {
                Box bx = std::move(stack.back());
                stack.pop_back();
                rect_boxes++;
                total_boxes++;
                Q legal_hi = (bx.d1b * bx.d1b + bx.d2b * bx.d2b - Q(4L)) / (Q(2L) * bx.d1b * bx.d2b);
                if (bx.ua > legal_hi) continue;
                if (bx.ua < legal_hi && legal_hi < bx.ub) {
                    auto [length, endpoint] = clip_length(bx.ua, bx.ub, legal_hi, true);
                    if (length < 0.999999) {
                        auto clipped = clip_bernstein_right_f64(bx.B, bx.err, 2, length);
                        bx.B = std::move(clipped.first);
                        bx.err = clipped.second;
                        bx.ub = endpoint;
                    }
                }
                double poly_ub = coefficient_upper(bx.B, bx.err);
                if (poly_ub <= 0.0) {
                    if (poly_ub > rect_max_ub) rect_max_ub = poly_ub;
                    drop_covered(bx);
                    continue;
                }
                double d1b_p = directed_float(bx.d1b, true);
                double d2b_p = directed_float(bx.d2b, true);
                double ua_p = directed_float(bx.ua, false);
                double pi_lb = Pi5_2_lower_corner_f64(d1b_p, d2b_p, ua_p, R);
                double diff_corner = outward_upper_difference(poly_ub, pi_lb);
                if (diff_corner <= 0.0) {
                    if (diff_corner > rect_max_ub) rect_max_ub = diff_corner;
                    drop_covered(bx);
                    continue;
                }
                Q dw1 = bx.d1b - bx.d1a, dw2 = bx.d2b - bx.d2a;
                const Q& dmax = dw2 > dw1 ? dw2 : dw1;
                if (bx.B.min_shape() > 1 && bx.depth >= 3 && py::le(bx.ub - bx.ua, 0.25) && py::le(dmax, 0.15)) {
                    std::array<std::pair<Q, Q>, 3> bounds = {std::make_pair(bx.d1a, bx.d1b), std::make_pair(bx.d2a, bx.d2b), std::make_pair(bx.ua, bx.ub)};
                    auto gradient = Pi5_2_grad_arb_box(frac_to_arb(bx.d1a).union_(frac_to_arb(bx.d1b)), frac_to_arb(bx.d2a).union_(frac_to_arb(bx.d2b)),
                                                       frac_to_arb(bx.ua).union_(frac_to_arb(bx.ub)), R);
                    if (gradient) {
                        std::optional<Arb> center;
                        try {
                            center = Pi5_2_arb_point(frac_to_arb((bx.d1a + bx.d1b) / Q(2L)), frac_to_arb((bx.d2a + bx.d2b) / Q(2L)),
                                                     frac_to_arb((bx.ua + bx.ub) / Q(2L)), R);
                        } catch (const ValueError&) {
                            center.reset();
                        }
                        if (center) {
                            double ub_mvt = mvt_upper(bx.B, bx.err, bounds, *gradient, *center);
                            if (ub_mvt <= 0.0) {
                                if (ub_mvt > rect_max_ub) rect_max_ub = ub_mvt;
                                drop_covered(bx);
                                continue;
                            }
                        }
                    }
                }
                if (bx.depth >= pair_max_depth)
                    throw ValueError("Condition (P) FAILED on rect (" + std::to_string(s1) + "," + std::to_string(s2) + ") box [" + fmt_q6(bx.d1a) + "," +
                                     fmt_q6(bx.d1b) + "]x[" + fmt_q6(bx.d2a) + "," + fmt_q6(bx.d2b) + "]x[" + fmt_q6(bx.ua) + "," + fmt_q6(bx.ub) +
                                     "]: poly_ub=" + py::format_e(poly_ub, 3) + ", pi_lb=" + py::format_e(pi_lb, 3));
                double w1 = (bx.d1b - bx.d1a).to_double() * 1.5;
                double w2 = (bx.d2b - bx.d2a).to_double() * 1.5;
                Q wu = bx.ub - bx.ua;
                if (py::ge(wu, w1) && py::ge(wu, w2)) {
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
    if (!pending.empty()) throw ValueError("a legal P regression witness reached no accepting tensor");
    js::Value out = js::Value::object();
    out.set("passed", js::Value::boolean(true));
    out.set("total_boxes", js::Value::integer(total_boxes));
    out.set("rects", rect_stats);
    out.set("covered_witness_orientations", js::Value::integer((long)witnesses.size()));
    return out;
}

// ---------- Condition (T_b) ----------

double pi5_3_ub_arb_on_u_box_canonical(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo,
                                       double c_hi, const Arb& R, const Arb& R_sq, std::optional<double> target_ub) {
    Arb h1 = Arb::from_double(d1) / 2L, h2 = Arb::from_double(d2) / 2L, h3 = Arb::from_double(d3) / 2L;
    Arb a_hi_a = Arb::from_double(a_hi), b_hi_a = Arb::from_double(b_hi), c_hi_a = Arb::from_double(c_hi);
    // Test 1
    Arb den1 = Arb(3L) + Arb(2L) * (a_hi_a + b_hi_a + c_hi_a);
    if (den1 > Arb(0L)) {
        Arb cs1 = py::pow(h1 + h2 + h3, 2L) / den1;
        if (cs1 >= R_sq) return 0.0;
    }
    // Test 2
    double am = 0.5 * (a_lo + a_hi), bm = 0.5 * (b_lo + b_hi), cm = 0.5 * (c_lo + c_hi);
    double det_m = 1.0 - am * am - bm * bm - cm * cm + 2.0 * am * bm * cm;
    if (det_m > 1e-9) {
        double c11 = 1.0 - cm * cm, c22 = 1.0 - bm * bm, c33 = 1.0 - am * am;
        double c12 = bm * cm - am, c13 = am * cm - bm, c23 = am * bm - cm;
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
    // Test 3
    double ub_simp = INF;
    Arb U12 = arb_box(a_lo, a_hi), U13 = arb_box(b_lo, b_hi), U23 = arb_box(c_lo, c_hi);
    Arb detG = Arb(1L) - U12 * U12 - U13 * U13 - U23 * U23 + Arb(2L) * U12 * U13 * U23;
    if (detG > Arb(0L)) {
        Arb C11 = Arb(1L) - U23 * U23, C22 = Arb(1L) - U13 * U13, C33 = Arb(1L) - U12 * U12;
        Arb C12 = U13 * U23 - U12, C13 = U12 * U23 - U13, C23 = U12 * U13 - U23;
        Arb lam1 = (C11 * h1 + C12 * h2 + C13 * h3) / detG;
        Arb lam2 = (C12 * h1 + C22 * h2 + C23 * h3) / detG;
        Arb lam3 = (C13 * h1 + C23 * h2 + C33 * h3) / detG;
        if (lam1 > Arb(0L) && lam2 > Arb(0L) && lam3 > Arb(0L)) {
            Arb p0_sq = h1 * lam1 + h2 * lam2 + h3 * lam3;
            if (p0_sq >= R_sq) return 0.0;
            double rem_hi = arb_upper_f64(R_sq - p0_sq);
            if (rem_hi <= 0.0) return 0.0;
            Arb denom = Arb(192L) * lam1 * lam2 * lam3 * detG.sqrt();
            if (denom > Arb(0L)) {
                ub_simp = arb_upper_f64(Arb::pi() * py::pow(Arb::from_double(rem_hi), 4L) / denom);
                if (target_ub && ub_simp <= *target_ub) return ub_simp;
            }
        }
    }
    // Test 4
    double p12 = Pi5_2_upper_corner_f64(d1, d2, a_hi, R);
    if (p12 == 0.0) return 0.0;
    if (target_ub && p12 <= *target_ub) return p12;
    double p13 = Pi5_2_upper_corner_f64(d1, d3, b_hi, R);
    if (p13 == 0.0) return 0.0;
    if (target_ub && p13 <= *target_ub) return p13;
    double p23 = Pi5_2_upper_corner_f64(d2, d3, c_hi, R);
    if (p23 == 0.0) return 0.0;
    return pymin(pymin(pymin(p12, p13), p23), ub_simp);
}

namespace {
struct V5 {
    static Arb arb_box(double lo, double hi) { return d5::arb_box(lo, hi); }
    static double arb_upper_f64(const Arb& x) { return d5::arb_upper_f64(x); }
    static double arb_lower_f64(const Arb& x) { return d5::arb_lower_f64(x); }
};
using Quad5 = quad::Bound<V5, 5>;
}  // namespace

double pi5_3_ub_arb_on_u_box(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
                             const Arb& R, const Arb& R_sq, std::optional<double> target_ub) {
    std::array<double, 6> bd = {a_lo, a_hi, b_lo, b_hi, c_lo, c_hi};
    double improved = Quad5::arb_simplex_bound_final(d1, d2, d3, bd, R, R_sq, target_ub);
    if (improved == 0. || (target_ub && improved <= *target_ub)) return improved;
    return pymin(improved, pi5_3_ub_arb_on_u_box_canonical(d1, d2, d3, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target_ub));
}

js::Value triple_geometry_extension() {
    js::Value v = js::Value::object();
    v.set("extension", js::Value::str("quadratic-simplex-moments-v3.5.2-target-aware-Taylor-prefactor-guard"));
    v.set("dimension", js::Value::integer(5));
    v.set("old_fallbacks_retained", js::Value::boolean(true));
    v.set("exact_simplex_first_two_moments", js::Value::boolean(true));
    v.set("curvature_bound_proved", js::Value::boolean(true));
    v.set("moment_bound_tried_first", js::Value::boolean(true));
    v.set("subdivision_fallback_retained", js::Value::boolean(true));
    return v;
}

std::string quadratic_module_sha256() { return srchash::COMMON_QUADRATIC_HPP; }

bool check_radial_pocket_on_u_box(double poly_ub, double d_lo, double d_hi, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo,
                                  double c_hi, const Arb& R, const Arb& R_sq, long max_rad_nodes) {
    double target = -poly_ub;
    if (d_lo <= 2.0) {
        double pi_fast = pi5_3_ub_arb_on_u_box(2.0, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
        if (outward_upper_sum({poly_ub, pi_fast}) <= 0.0) return true;
        if (c_hi <= 0.5) return false;
    } else {
        double p1 = pi5_3_ub_arb_on_u_box(d_lo, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
        if (outward_upper_sum({poly_ub, p1}) <= 0.0) {
            double p2 = pi5_3_ub_arb_on_u_box(2.0, d_lo, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
            if (outward_upper_sum({poly_ub, p2}) <= 0.0) {
                double p3 = pi5_3_ub_arb_on_u_box(2.0, 2.0, d_lo, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
                if (outward_upper_sum({poly_ub, p3}) <= 0.0) return true;
            }
        }
    }
    struct RB { double d1a, d1b, d2a, d2b, d3a, d3b; long rdepth; };
    std::vector<RB> stack;
    if (d_lo <= 2.0) stack.push_back({2.0, d_hi, 2.0, d_hi, 2.0, d_hi, 0});
    else {
        stack.push_back({d_lo, d_hi, 2.0, d_hi, 2.0, d_hi, 0});
        stack.push_back({2.0, d_hi, d_lo, d_hi, 2.0, d_hi, 0});
        stack.push_back({2.0, d_hi, 2.0, d_hi, d_lo, d_hi, 0});
    }
    long nodes = 0;
    auto amax = [](double x, double y) {
        Arb ax = Arb::from_double(x), ay = Arb::from_double(y);
        return arb_upper_f64((ax * ax + ay * ay - Arb(4L)) / (Arb(2L) * ax * ay));
    };
    while (!stack.empty()) {
        RB b = stack.back();
        stack.pop_back();
        nodes++;
        if (nodes > max_rad_nodes) return false;
        if (a_lo > 0.5) { if (amax(b.d1b, b.d2b) < a_lo) continue; }
        if (b_lo > 0.5) { if (amax(b.d1b, b.d3b) < b_lo) continue; }
        if (c_lo > 0.5) { if (amax(b.d2b, b.d3b) < c_lo) continue; }
        double pi_ub = pi5_3_ub_arb_on_u_box(b.d1a, b.d2a, b.d3a, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
        if (outward_upper_sum({poly_ub, pi_ub}) <= 0.0) continue;
        if (b.rdepth >= 36) return false;
        double w1 = b.d1b - b.d1a, w2 = b.d2b - b.d2a, w3 = b.d3b - b.d3a;
        if (w1 >= w2 && w1 >= w3) {
            double m = (b.d1a + b.d1b) / 2;
            stack.push_back({b.d1a, m, b.d2a, b.d2b, b.d3a, b.d3b, b.rdepth + 1});
            stack.push_back({m, b.d1b, b.d2a, b.d2b, b.d3a, b.d3b, b.rdepth + 1});
        } else if (w2 >= w3) {
            double m = (b.d2a + b.d2b) / 2;
            stack.push_back({b.d1a, b.d1b, b.d2a, m, b.d3a, b.d3b, b.rdepth + 1});
            stack.push_back({b.d1a, b.d1b, m, b.d2b, b.d3a, b.d3b, b.rdepth + 1});
        } else {
            double m = 0.5 * (b.d3a + b.d3b);
            stack.push_back({b.d1a, b.d1b, b.d2a, b.d2b, b.d3a, m, b.rdepth + 1});
            stack.push_back({b.d1a, b.d1b, b.d2a, b.d2b, m, b.d3b, b.rdepth + 1});
        }
    }
    return true;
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
std::array<Q, 6> restrict_bounds(const std::array<Q, 6>& root, const std::vector<std::pair<long, long>>& path) {
    std::array<Q, 6> b = root;
    for (const auto& [axis, side] : path) {
        py::require(axis == widest(b));
        py::require(side == 0 || side == 1);
        b = split_bounds(b, (int)axis, (int)side);
    }
    return b;
}

struct Node {
    double key;  // -coefficient_upper(B, err)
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

js::Value verify_condition_T(const Arb& R, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs,
                             const std::vector<Block>& Bs, const TOptions& options) {
    long n_blk = (long)shells.size();
    // Python -O strips the lemma's assertions, so prove() returns and the guard then refuses. In C++
    // the analog is a build with NDEBUG (or the guard controls' optimized probe); refuse before the
    // lemma runs, with the same guard message.
    if (polylemma::built_with_ndebug() || options.lemma == LemmaMode::kOptimized)
        throw ValueError("Condition (T_polynomial) FAILED: lemma guard: Python -O strips the lemma's own assertions (C++: NDEBUG build)");
    js::Value poly_lemma;
    try {
        if (options.lemma == LemmaMode::kStubModule || options.lemma == LemmaMode::kStubFunction) {
            poly_lemma = js::Value::object();
            poly_lemma.set("status", js::Value::str("LEMMA_DISABLED"));
        } else {
            poly_lemma = prove_polynomial_lemma(5, R, R_sq, shells, degs, Bs);
        }
    } catch (const py::AssertionError& e) {
        throw ValueError(std::string("Condition (T_polynomial) FAILED: ") + e.what());
    }
    js::Value poly_guard;
    if (options.lemma == LemmaMode::kStubModule) throw ValueError("Condition (T_polynomial) FAILED: lemma guard: polynomial helper module missing or changed");
    if (options.lemma == LemmaMode::kStubFunction) throw ValueError("Condition (T_polynomial) FAILED: lemma guard: prove() is not the hash-pinned helper function");
    poly_guard = require_polynomial_lemma(poly_lemma, 5, shells, degs, Bs, options.lemma == LemmaMode::kOptimized);
    const double poly_cap = 0.0;
    std::vector<QT3> RB_tensors;
    for (long j = 0; j < n_blk; j++) RB_tensors.push_back(build_RB_monomial_3d(Bs[j], degs[j]));
    QT3 G_mono(3, 3, 3);
    for (auto& x : G_mono.a) x = Q(0L);
    G_mono(0, 0, 0) = Q(1L);
    G_mono(2, 0, 0) = Q(-1L);
    G_mono(0, 2, 0) = Q(-1L);
    G_mono(0, 0, 2) = Q(-1L);
    G_mono(1, 1, 1) = Q(2L);

    js::Value shell_stats = js::Value::array();
    long total_boxes = 0;
    std::vector<long> shells_to_run;
    if (options.component) shells_to_run.push_back(options.component->shell_index);
    else for (long b = 0; b < n_blk; b++) if (b != options.skip_shell) shells_to_run.push_back(b);

    for (long b : shells_to_run) {
        Q d_lo_fr = b == 0 ? Q(2L) : shells[b - 1];
        const Q& d_hi_fr = shells[b];
        double d_lo_f = arb_lower_f64(frac_to_arb(d_lo_fr));
        double d_hi_f = arb_upper_f64(frac_to_arb(d_hi_fr));
        Q umax_fr = Q(1L) - Q(2L) / (d_hi_fr * d_hi_fr);
        double umax_f = arb_upper_f64(frac_to_arb(umax_fr));
        long deg_b = 0;
        for (long j = b; j < n_blk; j++) deg_b = std::max(deg_b, degs[j]);
        QT3 C_b(deg_b + 1, deg_b + 1, deg_b + 1);
        for (auto& x : C_b.a) x = Q(0L);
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
        push(Node{-coefficient_upper(B_root, err_root), uid, Q(-1L), umax_box_fr, Q(-1L), umax_box_fr, Q(-1L), umax_box_fr, B_root, err_root,
                  G_root, gerr_root, 0});
        uid += 1;
        if (options.component) {
            // canonical_T_components.restrict_heap: walk the component path with the same splits.
            Node* n0 = heap.top();
            heap.pop();
            py::require(heap.empty());
            py::require(n0->uid == 0 && n0->depth == 0);
            std::array<Q, 6> bounds = {n0->a0, n0->a1, n0->b0, n0->b1, n0->c0, n0->c1};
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
            storage.clear();
            push(Node{-coefficient_upper(B, err), 0, bounds[0], bounds[1], bounds[2], bounds[3], bounds[4], bounds[5], B, err, G, gerr, depth});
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
            if (coefficient_upper(G, gerr) < 0.0) continue;
            double poly_ub = pymin(coefficient_upper(B, err), poly_cap);
            auto zero_region = [&]() { return py::le(a1, pair_u_thresh) || py::le(a1 + b1 + c1, cs_sum_thresh); };
            if (poly_ub <= 0.0 && zero_region()) {
                if (poly_ub > b_max_poly_zero_region) b_max_poly_zero_region = poly_ub;
                continue;
            }
            Arb A_iv = frac_to_arb(a0).union_(frac_to_arb(a1));
            Arb B_iv = frac_to_arb(b0).union_(frac_to_arb(b1));
            Arb ab_iv = A_iv * B_iv;
            double rad_sq_hi = pymax(0.0, arb_upper_f64((Arb(1L) - A_iv * A_iv) * (Arb(1L) - B_iv * B_iv)));
            Arb rad_hi = Arb::from_double(rad_sq_hi).sqrt();
            double c_psd_lo = arb_lower_f64(ab_iv - rad_hi);
            double c_psd_hi = arb_upper_f64(ab_iv + rad_hi);
            Q cpl = Q::from_double(c_psd_lo), cph = Q::from_double(c_psd_hi);
            Q c_req_lo = c0;
            if (b0 > c_req_lo) c_req_lo = b0;
            if (cpl > c_req_lo) c_req_lo = cpl;
            Q c_req_hi = cph < c1 ? cph : c1;
            if (c_req_lo > c_req_hi) continue;
            bool clipped = false;
            Q cw = c1 - c0;
            if (cw > Q(0L) && c0 < c_req_hi && c_req_hi < c1 - cw / Q(20L)) {
                auto [t_r, endpoint] = clip_length(c0, c1, c_req_hi, true);
                if (t_r < 0.999999) {
                    auto cb = clip_bernstein_right_f64(B, err, 2, t_r);
                    auto cg = clip_bernstein_right_f64(G, gerr, 2, t_r);
                    B = std::move(cb.first); err = cb.second;
                    G = std::move(cg.first); gerr = cg.second;
                    c1 = endpoint;
                    cw = c1 - c0;
                    clipped = true;
                }
            }
            if (cw > Q(0L) && c0 + cw / Q(20L) < c_req_lo && c_req_lo < c1) {
                auto [len_l, endpoint] = clip_length(c0, c1, c_req_lo, false);
                if (len_l < 0.999999) {
                    auto cb = clip_bernstein_left_by_len_f64(B, err, 2, len_l);
                    auto cg = clip_bernstein_left_by_len_f64(G, gerr, 2, len_l);
                    B = std::move(cb.first); err = cb.second;
                    G = std::move(cg.first); gerr = cg.second;
                    c0 = endpoint;
                    clipped = true;
                }
            }
            if (clipped) {
                poly_ub = pymin(coefficient_upper(B, err), poly_cap);
                if (poly_ub <= 0.0 && zero_region()) {
                    if (poly_ub > b_max_poly_zero_region) b_max_poly_zero_region = poly_ub;
                    continue;
                }
            }
            if (poly_ub < 0.0 && !zero_region()) {
                b_active_checks++;
                Q wa = a1 - a0, wb = b1 - b0, wc = c1 - c0;
                Q wmax = wa;
                if (wb > wmax) wmax = wb;
                if (wc > wmax) wmax = wc;
                long max_rad = py::le(wmax, 0.06) ? 250 : 25;
                if (check_radial_pocket_on_u_box(poly_ub, d_lo_f, d_hi_f, directed_float(a0, false), directed_float(a1, true), directed_float(b0, false),
                                                 directed_float(b1, true), directed_float(c0, false), directed_float(c1, true), R, R_sq, max_rad))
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
                            if (*av <= *bv && *bv <= *cv && coefficient_lower(B(i, j, k), err) > 1e-12) {
                                Q det_v = Q(1L) - *av * *av - *bv * *bv - *cv * *cv + Q(2L) * *av * *bv * *cv;
                                if (py::gt(det_v, 1e-10))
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
                push(Node{-coefficient_upper(sb.left, sb.err), uid, a0, am, b0, b1, c0, c1, sb.left, sb.err, sg.left, sg.err, depth + 1}); uid++;
                push(Node{-coefficient_upper(sb.right, sb.err), uid, am, a1, b0, b1, c0, c1, sb.right, sb.err, sg.right, sg.err, depth + 1}); uid++;
            } else if (wb >= wc) {
                Q bm = (b0 + b1) / Q(2L);
                Split sb = split_bernstein_axis_f64(B, err, 1);
                Split sg = split_bernstein_axis_f64(G, gerr, 1);
                push(Node{-coefficient_upper(sb.left, sb.err), uid, a0, a1, b0, bm, c0, c1, sb.left, sb.err, sg.left, sg.err, depth + 1}); uid++;
                push(Node{-coefficient_upper(sb.right, sb.err), uid, a0, a1, bm, b1, c0, c1, sb.right, sb.err, sg.right, sg.err, depth + 1}); uid++;
            } else {
                Q cm = (c0 + c1) / Q(2L);
                Split sb = split_bernstein_axis_f64(B, err, 2);
                Split sg = split_bernstein_axis_f64(G, gerr, 2);
                push(Node{-coefficient_upper(sb.left, sb.err), uid, a0, a1, b0, b1, c0, cm, sb.left, sb.err, sg.left, sg.err, depth + 1}); uid++;
                push(Node{-coefficient_upper(sb.right, sb.err), uid, a0, a1, b0, b1, cm, c1, sb.right, sb.err, sg.right, sg.err, depth + 1}); uid++;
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

void init_module() {
    py::ctx.set_dps(65);
    check_runtime_binary64_arrays();
}

}  // namespace d5
