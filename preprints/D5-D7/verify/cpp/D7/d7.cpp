// C++ port of verify/D7/verify_d7_bonferroni.py; see d7.hpp.
#include "d7.hpp"
#include "identity.hpp"
#include "earlier_verifier.hpp"

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <cerrno>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <limits>
#include <map>
#include <string_view>

#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"

namespace d7 {

using py::ArithmeticError;
using py::ValueError;
using d5::arb_lower_f64;
using d5::arb_upper_f64;
using d5::directed_float;
using d5::frac_to_arb;
using d5::outward_upper_difference;
using d5::outward_upper_sum;
constexpr double INF = std::numeric_limits<double>::infinity();

const char* VERIFIER_VERSION = "d7-bonferroni-v1";
const char* CERT_TYPE = "d7_coupled_nested_bonferroni_v1";

inline double pymax(double a, double b) { return b > a ? b : a; }
inline double pymin(double a, double b) { return b < a ? b : a; }

void init_module() {
    py::ctx.set_dps(65);
    d5::check_runtime_binary64_arrays();
}

// The analog of `sys.flags.optimize or not __debug__`: this translation unit built with NDEBUG.
bool built_with_ndebug() {
#ifdef NDEBUG
    return true;
#else
    return false;
#endif
}
void require_no_ndebug() {
    if (built_with_ndebug()) throw ValueError("run without -O (this binary was built with NDEBUG)");
}

std::string short_type_name(const char* type_name) {
    std::string s = type_name;
    size_t dot = s.rfind('.');
    return dot == std::string::npos ? s : s.substr(dot + 1);
}

// ---------- Exact Rational Polynomials specific to n = 7 ----------

std::vector<Poly> gegenbauer_7d_rat(long D) {
    Q lam(5L, 2L);
    std::vector<Poly> C{Poly{Q(1L)}};
    if (D >= 1) C.push_back(Poly{Q(0L), Q(2L) * lam});
    for (long k = 2; k <= D; k++) {
        Poly t1 = d5::poly_mul(Poly{Q(0L), Q(2L, k) * (Q(k) + lam - Q(1L))}, C[k - 1]);
        Poly t2 = d5::poly_scale(C[k - 2], -((Q(k) + Q(2L) * lam - Q(2L)) / Q(k)));
        C.push_back(d5::poly_add(t1, t2));
    }
    std::vector<Poly> P;
    for (long k = 0; k <= D; k++) {
        Q norm((k + 1) * (k + 2) * (k + 3) * (k + 4), 24L);
        P.push_back(d5::poly_scale(C[k], Q(1L, 1L) / norm));
    }
    return P;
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
    Dict3 nz;
    for (auto& [kk, vv] : out) if (!vv.is_zero()) nz.emplace(kk, vv);
    return nz;
}

static Dict3 lin_3d(const Dict3& A, const Dict3& B, const Q& sa, const Q& sb) {
    Dict3 out;
    for (const auto& [kk, vv] : A) out.emplace(kk, sa * vv);
    for (const auto& [kk, vv] : B) {
        auto it = out.find(kk);
        if (it == out.end()) out.emplace(kk, Q(0L) + sb * vv);
        else it->second = it->second + sb * vv;
    }
    Dict3 nz;
    for (auto& [kk, vv] : out) if (!vv.is_zero()) nz.emplace(kk, vv);
    return nz;
}

Dict3 build_Q_k_3d_rat(long k) {
    if (k == 0) return Dict3{{{0, 0, 0}, Q(1L)}};
    Dict3 z_poly{{{0, 0, 1}, Q(1L)}, {{1, 1, 0}, Q(-1L)}};
    Dict3 s_poly{{{0, 0, 0}, Q(1L)}, {{2, 0, 0}, Q(-1L)}, {{0, 2, 0}, Q(-1L)}, {{2, 2, 0}, Q(1L)}};
    Dict3 Q0{{{0, 0, 0}, Q(1L)}};
    Dict3 Q1 = z_poly;
    for (long j = 2; j <= k; j++) {
        Dict3 Q2 = lin_3d(mul_3d(z_poly, Q1), mul_3d(s_poly, Q0), Q(2 * j + 2, j + 3), -Q(j - 1, j + 3));
        Q0 = Q1;
        Q1 = Q2;
    }
    return Q1;
}

QT3 build_RB_monomial_3d(const Block& blk, long deg) {
    std::vector<Poly> L = d5::legendre_polys_rat(deg);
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
        if (!(e[0] <= deg && e[1] <= deg && e[2] <= deg))
            throw ValueError("Unexpected degree (" + std::to_string(e[0]) + "," + std::to_string(e[1]) + "," + std::to_string(e[2]) + ") > " +
                             std::to_string(deg));
        Q v6 = val / Q(6L);
        for (const auto& p : perms) C(e[p[0]], e[p[1]], e[p[2]]) += v6;
    }
    return C;
}

// ---------- Exact 200-Bit Arb D7 Geometry ----------

Arb V7_arb(const Arb& R) { return (Arb(16L) * py::pow(Arb::pi(), 3L) / Arb(105L)) * py::pow(R, 7L); }

std::vector<Arb> S7_poly_coeffs_arb(const Arb& R) {
    Arb pi3 = py::pow(Arb::pi(), 3L);
    return {pi3 * Arb(8L) / Arb(105L) * py::pow(R, 7L),
            -pi3 / Arb(12L) * py::pow(R, 6L),
            Arb(0L),
            pi3 / Arb(48L) * py::pow(R, 4L),
            Arb(0L),
            -pi3 / Arb(320L) * py::pow(R, 2L),
            Arb(0L),
            pi3 / Arb(5376L)};
}

Arb S7_point_arb(const Arb& d, const Arb& R) {
    Arb res(0L), p(1L);
    for (const auto& c : S7_poly_coeffs_arb(R)) {
        res = res + c * p;
        p = p * d;
    }
    return res;
}

static Arb G7_P(const Arb& h, const Arb& r2) {
    Arb h2 = h * h;
    return h * (Arb(35L) * py::pow(r2, 3L) - Arb(35L) * r2 * r2 * h2 + Arb(21L) * r2 * h2 * h2 - Arb(5L) * py::pow(h2, 3L)) / Arb(16L);
}

Arb G7_arb(const Arb& h, const Arb& x, const Arb& R) {
    Arb r2 = R * R;
    Arb h2 = h * h;
    Arb c = x.cos();
    Arb s = x.sin();
    Arb sec2 = Arb(1L) / (c * c);
    Arb w = r2 - h2 * sec2;
    if (!(w > 0L)) throw ValueError("G7_arb: undecided or nonpositive interior radicand");
    Arb sw = w.sqrt();
    Arb t = s / c;
    Arb t2 = t * t;
    Arb a0 = h2 * (Arb(29L) * r2 * r2 - Arb(32L) * r2 * h2 + Arb(11L) * h2 * h2) / Arb(16L);
    Arb a1 = h2 * h2 * (Arb(13L) * h2 - Arb(19L) * r2) / Arb(24L);
    Arb a2 = py::pow(h2, 3L) / Arb(6L);
    return py::pow(R, 7L) * Arb::atan2(R * s, c * sw) - G7_P(h, r2) * Arb::atan2(h * t, sw) - t * sw * (a0 + a1 * t2 + a2 * t2 * t2);
}

Arb G7_endpoint_arb(const Arb& h, long sgn, const Arb& R) {
    return Arb(sgn) * (Arb::pi() / 2L) * (py::pow(R, 7L) - G7_P(h, R * R));
}

Arb H7_arb(const Arb& h, const Arb& x, const Arb& R) {
    Arb r2 = R * R;
    Arb h2 = h * h;
    Arb c = x.cos();
    Arb s = x.sin();
    Arb sec2 = Arb(1L) / (c * c);
    Arb w = r2 - h2 * sec2;
    if (!(w > 0L)) throw ValueError("H7_arb: w non-positive");
    Arb sw = w.sqrt();
    Arb t = s / c;
    Arb t2 = t * t;
    Arb q = r2 - h2;
    return (Arb(5L) * py::pow(q, 3L) / (Arb(16L) * h)) * Arb::atan2(h * t, sw) +
           t * sw * (Arb(11L) * q * q / Arb(16L) - Arb(13L) * h2 * q / Arb(24L) * t2 + h2 * h2 / Arb(6L) * t2 * t2);
}

Arb H7_endpoint_arb(const Arb& h, long sgn, const Arb& R) {
    Arb q = R * R - h * h;
    return Arb(sgn) * (Arb::pi() / 2L) * (Arb(5L) * py::pow(q, 3L) / (Arb(16L) * h));
}

static Arb pi7_2_pref() { return Arb(8L) * py::pow(Arb::pi(), 2L) / Arb(105L); }

Arb Pi7_2_arb_point(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R) {
    Arb h1 = d1 / 2L;
    Arb h2 = d2 / 2L;
    if (h1 >= R || h2 >= R) return Arb(0L);
    if (!(h1 < R && h2 < R)) throw ValueError("undecided cap height");
    if (u == Arb(-1L)) return Arb(0L);
    if (u == Arb(1L)) {
        if (!(d1 >= d2 || d2 >= d1)) throw ValueError("undecided parallel heights");
        const Arb& dm = d1 >= d2 ? d1 : d2;
        return S7_point_arb(dm, R);
    }
    if (!(-1L < u && u < 1L)) throw ValueError("undecided angle");
    Arb a1 = (h1 / R).acos();
    Arb a2 = (h2 / R).acos();
    Arb gamma = u.acos();
    if (gamma >= a1 + a2) return Arb(0L);
    if (!(gamma < a1 + a2)) throw ValueError("undecided overlap");
    bool use_L_a1 = (-a1) >= (gamma - a2);
    bool use_L_a2 = (gamma - a2) >= (-a1);
    bool use_U_a1 = a1 <= (gamma + a2);
    bool use_U_a2 = (gamma + a2) <= a1;
    if (!(use_L_a1 || use_L_a2) || !(use_U_a1 || use_U_a2)) throw ValueError("Ambiguous L/U branch in Pi7_2_arb_point");
    Arb L = use_L_a1 ? -a1 : (gamma - a2);
    Arb U = use_U_a1 ? a1 : (gamma + a2);
    if (L >= U) return Arb(0L);
    Arb sg = gamma.sin();
    Arb pc = Arb::atan2(h2 - h1 * u, h1 * sg);
    Arb pref = pi7_2_pref();
    if (pc <= L) {
        Arb g_U = use_U_a1 ? G7_endpoint_arb(h1, +1, R) : G7_arb(h1, U, R);
        Arb g_L = use_L_a1 ? G7_endpoint_arb(h1, -1, R) : G7_arb(h1, L, R);
        return pref * (g_U - g_L);
    }
    if (pc >= U) {
        Arb g_U = use_U_a2 ? G7_endpoint_arb(h2, +1, R) : G7_arb(h2, U - gamma, R);
        Arb g_L = use_L_a2 ? G7_endpoint_arb(h2, -1, R) : G7_arb(h2, L - gamma, R);
        return pref * (g_U - g_L);
    }
    if (!(L < pc && pc < U)) throw ValueError("undecided interior split");
    Arb g2_pc = G7_arb(h2, pc - gamma, R);
    Arb g2_L = use_L_a2 ? G7_endpoint_arb(h2, -1, R) : G7_arb(h2, L - gamma, R);
    Arb g1_U = use_U_a1 ? G7_endpoint_arb(h1, +1, R) : G7_arb(h1, U, R);
    Arb g1_pc = G7_arb(h1, pc, R);
    return pref * (g2_pc - g2_L + g1_U - g1_pc);
}

std::optional<std::array<Arb, 3>> Pi7_2_grad_arb_box(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R) {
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
    Arb du, dd1, dd2;
    try {
        du = (pi7_2_pref() / sg) * py::pow(rem, 3L) * rem.sqrt();
        Arb c = Arb(4L) * py::pow(Arb::pi(), 2L) / Arb(15L);
        Arb h1_U = U_is_a1 ? H7_endpoint_arb(h1, +1, R) : H7_arb(h1, U, R);
        Arb h1_pc = H7_arb(h1, pc, R);
        dd1 = -c * h1 * (h1_U - h1_pc);
        Arb h2_pc = H7_arb(h2, pc - gamma, R);
        Arb h2_L = L_is_a2 ? H7_endpoint_arb(h2, -1, R) : H7_arb(h2, L - gamma, R);
        dd2 = -c * h2 * (h2_pc - h2_L);
    } catch (const ValueError&) {
        return std::nullopt;
    }
    if (!(du.is_finite() && dd1.is_finite() && dd2.is_finite())) return std::nullopt;
    return std::array<Arb, 3>{dd1, dd2, du};
}

double Pi7_2_lower_corner_f64(double d1_hi, double d2_hi, double u_lo, const Arb& R) {
    try {
        Arb val = Pi7_2_arb_point(Arb::from_double(d1_hi), Arb::from_double(d2_hi), Arb::from_double(u_lo), R);
        return pymax(0.0, arb_lower_f64(val));
    } catch (const ValueError&) {
        return 0.0;
    } catch (const ArithmeticError&) {
        return 0.0;
    }
}

double Pi7_2_upper_corner_f64(double d1_lo, double d2_lo, double u_hi, const Arb& R) {
    try {
        Arb val = Pi7_2_arb_point(Arb::from_double(d1_lo), Arb::from_double(d2_lo), Arb::from_double(u_hi), R);
        return pymax(0.0, arb_upper_f64(val));
    } catch (const ValueError&) {
    } catch (const ArithmeticError&) {
    }
    // S_7(max(d1_lo, d2_lo)) bounds the overlap of the two caps (the cap of the larger distance
    // contains the overlap); S_7 is decreasing on [0, 2R].
    Arb dm = Arb::from_double(pymax(d1_lo, d2_lo));
    if (dm >= 2L * R) return 0.0;
    if (!(dm < 2L * R)) return arb_upper_f64(V7_arb(R));
    return pymax(0.0, arb_upper_f64(S7_point_arb(dm, R)));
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
    auto S7 = S7_poly_coeffs_arb(R);
    double max_ub_all = -INF;
    long total_boxes = 0, offset = 0;
    for (long seg = 0; seg <= n_blk; seg++) {
        long rk = rs[seg];
        const Q& a_fr = anchors[seg];
        const Q& b_basis_fr = anchors[seg + 1];
        Arb b_phys_arb = seg < n_blk ? frac_to_arb(b_basis_fr) : Arb(2L) * R;
        auto L = d5::legendre_polys_rat(rk - 1);
        Q alpha = Q(2L, 1L) / (b_basis_fr - a_fr);
        Q beta = -Q(2L, 1L) * a_fr / (b_basis_fr - a_fr) - Q(1L, 1L);
        std::vector<Poly> pm_d;
        for (long m = 0; m < rk; m++) pm_d.push_back(d5::poly_compose_affine(L[m], alpha, beta));
        Q c_sum(0L);
        for (long j = seg; j < n_blk; j++) c_sum += c_Bs[j];
        Poly rat_poly{c_sum};
        for (long i = 0; i < rk; i++) {
            const Q& zi = z[offset + i];
            if (!zi.is_zero()) rat_poly = d5::poly_add(rat_poly, d5::poly_scale(pm_d[i], zi));
            for (long j = 0; j < rk; j++) {
                const Q& aij = A_sum[offset + i][offset + j];
                if (!aij.is_zero()) rat_poly = d5::poly_add(rat_poly, d5::poly_scale(d5::poly_mul(pm_d[i], pm_d[j]), aij / Q(2L)));
            }
        }
        long deg_d = std::max((long)S7.size() - 1, (long)rat_poly.size() - 1);
        std::vector<Arb> coeffs(deg_d + 1, Arb(0L));
        for (size_t k = 0; k < S7.size(); k++) coeffs[k] = coeffs[k] + S7[k];
        for (size_t k = 0; k < rat_poly.size(); k++) coeffs[k] = coeffs[k] + frac_to_arb(rat_poly[k]);
        struct Item { Q lo, hi; long depth; };
        std::vector<Item> stack;
        stack.push_back({a_fr, seg < n_blk ? b_basis_fr : Q::from_double(arb_upper_f64(b_phys_arb)), 0});
        double seg_max = -INF;
        while (!stack.empty()) {
            Item it = stack.back();
            stack.pop_back();
            total_boxes++;
            auto M = d5::power_to_bernstein_matrix_arb(deg_d, frac_to_arb(it.lo), frac_to_arb(it.hi));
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

// ---------- Condition (P): Exact 3D Pair Verification, by components ----------

PRect build_P_rect(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs, long D,
                   const std::vector<Matrix>& As, const std::vector<Poly>& H_Bs, long s1, long s2) {
    long n_blk = (long)shells.size();
    std::vector<Q> anchors{Q(2L)};
    for (const auto& s : shells) anchors.push_back(s);
    anchors.push_back(d_end_basis);
    auto P7 = gegenbauer_7d_rat(D);
    std::vector<long> offsets;
    long off = 0;
    std::vector<std::vector<Poly>> seg_polys;
    for (long seg = 0; seg <= n_blk; seg++) {
        long rk = rs[seg];
        offsets.push_back(off);
        off += rk;
        const Q &a_fr = anchors[seg], &b_fr = anchors[seg + 1];
        auto L = d5::legendre_polys_rat(rk - 1);
        Q alpha = Q(2L, 1L) / (b_fr - a_fr);
        Q beta = -Q(2L, 1L) * a_fr / (b_fr - a_fr) - Q(1L, 1L);
        std::vector<Poly> ps;
        for (long m = 0; m < rk; m++) ps.push_back(d5::poly_compose_affine(L[m], alpha, beta));
        seg_polys.push_back(ps);
    }
    long deg_u = D;
    Poly H_active{Q(0L)};
    for (long j = s2; j < n_blk; j++) {
        H_active = d5::poly_add(H_active, H_Bs[j]);
        deg_u = std::max(deg_u, (long)H_Bs[j].size() - 1);
    }
    long d_deg1 = rs[s1] - 1, d_deg2 = rs[s2] - 1;
    QT3 C(d_deg1 + 1, d_deg2 + 1, deg_u + 1);
    long off1 = offsets[s1], off2 = offsets[s2];
    const auto &p1_list = seg_polys[s1], &p2_list = seg_polys[s2];
    for (long k = 0; k <= D; k++) {
        const Matrix& Ak = As[k];
        const Poly& Pk = P7[k];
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
    Q outer = two_r < d_end_basis ? two_r : d_end_basis;  // min(d_end_basis, Fraction(...))
    if (outer * outer >= Q(8L)) throw ValueError("cannot use monotonicity beyond 2sqrt(2)");
    Q d1_lo0 = anchors[s1], d1_hi0 = outer < anchors[s1 + 1] ? outer : anchors[s1 + 1];
    Q d2_lo0 = anchors[s2], d2_hi0 = outer < anchors[s2 + 1] ? outer : anchors[s2 + 1];
    if (!(d1_lo0 < d1_hi0 && d2_lo0 < d2_hi0)) throw ValueError("empty pair rectangle");
    Q cosine_hi = (d1_hi0 * d1_hi0 + d2_hi0 * d2_hi0 - Q(4L)) / (Q(2L) * d1_hi0 * d2_hi0);
    PRect out;
    out.C = std::move(C);
    out.root = {d1_lo0, d1_hi0, d2_lo0, d2_hi0, Q(-1L), cosine_hi};
    return out;
}

std::vector<std::pair<Q, Q>> split_interval(const Q& lo, const Q& hi, long n) {
    std::vector<Q> pts;
    for (long i = 0; i <= n; i++) pts.push_back(lo + (hi - lo) * Q(i, n));
    std::vector<std::pair<Q, Q>> out;
    for (long i = 0; i < n; i++) out.push_back({pts[i], pts[i + 1]});
    return out;
}

PResult verify_P_box(const Arb& R, const QT3& C_rat, const std::array<Q, 6>& box, long s1, long s2) {
    const Q &d1_lo0 = box[0], &d1_hi0 = box[1], &d2_lo0 = box[2], &d2_hi0 = box[3], &u_lo0 = box[4], &u_hi0 = box[5];
    auto [B_root, err_root] = d5::tensor3_monomial_to_bernstein_f64_with_err(C_rat, frac_to_arb(d1_lo0), frac_to_arb(d1_hi0), frac_to_arb(d2_lo0),
                                                                              frac_to_arb(d2_hi0), frac_to_arb(u_lo0), frac_to_arb(u_hi0));
    struct Box { Q d1a, d1b, d2a, d2b, ua, ub; T3 B; double err; long depth; };
    std::vector<Box> stack;
    stack.push_back({d1_lo0, d1_hi0, d2_lo0, d2_hi0, u_lo0, u_hi0, B_root, err_root, 0});
    PResult res;
    res.max_ub = -INF;
    const Q q_quarter(1L, 4L), q_315(3L, 20L), q_32(3L, 2L);
    while (!stack.empty()) {
        Box bx = std::move(stack.back());
        stack.pop_back();
        res.boxes++;
        Q legal_hi = (bx.d1b * bx.d1b + bx.d2b * bx.d2b - Q(4L)) / (Q(2L) * bx.d1b * bx.d2b);
        if (bx.ua > legal_hi) continue;
        if (bx.ua < legal_hi && legal_hi < bx.ub) {
            auto [length, endpoint] = d5::clip_length(bx.ua, bx.ub, legal_hi, true);
            if (length < 0.999999) {
                auto clipped = d5::clip_bernstein_right_f64(bx.B, bx.err, 2, length);
                bx.B = std::move(clipped.first);
                bx.err = clipped.second;
                bx.ub = endpoint;
            }
        }
        double poly_ub = d5::coefficient_upper(bx.B, bx.err);
        if (poly_ub <= 0.0) {
            res.max_ub = pymax(res.max_ub, poly_ub);
            continue;
        }
        double d1b_p = directed_float(bx.d1b, true);
        double d2b_p = directed_float(bx.d2b, true);
        double ua_p = directed_float(bx.ua, false);
        double pi_lb = Pi7_2_lower_corner_f64(d1b_p, d2b_p, ua_p, R);
        double diff_corner = outward_upper_difference(poly_ub, pi_lb);
        if (diff_corner <= 0.0) {
            res.max_ub = pymax(res.max_ub, diff_corner);
            continue;
        }
        Q dw1 = bx.d1b - bx.d1a, dw2 = bx.d2b - bx.d2a;
        const Q& dmax = dw2 > dw1 ? dw2 : dw1;
        if (bx.B.min_shape() > 1 && bx.depth >= 3 && (bx.ub - bx.ua) <= q_quarter && dmax <= q_315) {
            std::array<std::pair<Q, Q>, 3> bounds = {std::make_pair(bx.d1a, bx.d1b), std::make_pair(bx.d2a, bx.d2b), std::make_pair(bx.ua, bx.ub)};
            auto gradient = Pi7_2_grad_arb_box(frac_to_arb(bx.d1a).union_(frac_to_arb(bx.d1b)), frac_to_arb(bx.d2a).union_(frac_to_arb(bx.d2b)),
                                               frac_to_arb(bx.ua).union_(frac_to_arb(bx.ub)), R);
            if (gradient) {
                std::optional<Arb> center;
                try {
                    center = Pi7_2_arb_point(frac_to_arb((bx.d1a + bx.d1b) / Q(2L)), frac_to_arb((bx.d2a + bx.d2b) / Q(2L)),
                                             frac_to_arb((bx.ua + bx.ub) / Q(2L)), R);
                } catch (const ValueError&) {
                    center.reset();
                } catch (const ArithmeticError&) {
                    center.reset();
                }
                if (center && center->is_finite()) {
                    double ub_mvt = d5::mvt_upper(bx.B, bx.err, bounds, *gradient, *center);
                    if (ub_mvt <= 0.0) {
                        res.max_ub = pymax(res.max_ub, ub_mvt);
                        res.mvt_closed++;
                        continue;
                    }
                }
            }
        }
        if (bx.depth >= 72)
            throw ValueError("Condition (P) FAILED on rect (" + std::to_string(s1) + ", " + std::to_string(s2) + ") box [" +
                             py::format_f(bx.d1a.to_double(), 9) + "," + py::format_f(bx.d1b.to_double(), 9) + "]x[" +
                             py::format_f(bx.d2a.to_double(), 9) + "," + py::format_f(bx.d2b.to_double(), 9) + "]x[" +
                             py::format_f(bx.ua.to_double(), 9) + "," + py::format_f(bx.ub.to_double(), 9) + "]: poly_ub=" +
                             py::format_e(poly_ub, 3) + ", pi_lb=" + py::format_e(pi_lb, 3));
        Q w1 = (bx.d1b - bx.d1a) * q_32;
        Q w2 = (bx.d2b - bx.d2a) * q_32;
        Q wu = bx.ub - bx.ua;
        if (wu >= w1 && wu >= w2) {
            Q um = (bx.ua + bx.ub) / Q(2L);
            d5::Split sp = d5::split_bernstein_axis_f64(bx.B, bx.err, 2);
            stack.push_back({bx.d1a, bx.d1b, bx.d2a, bx.d2b, bx.ua, um, std::move(sp.left), sp.err, bx.depth + 1});
            stack.push_back({bx.d1a, bx.d1b, bx.d2a, bx.d2b, um, bx.ub, std::move(sp.right), sp.err, bx.depth + 1});
        } else if (w1 >= w2) {
            Q dm = (bx.d1a + bx.d1b) / Q(2L);
            d5::Split sp = d5::split_bernstein_axis_f64(bx.B, bx.err, 0);
            stack.push_back({bx.d1a, dm, bx.d2a, bx.d2b, bx.ua, bx.ub, std::move(sp.left), sp.err, bx.depth + 1});
            stack.push_back({dm, bx.d1b, bx.d2a, bx.d2b, bx.ua, bx.ub, std::move(sp.right), sp.err, bx.depth + 1});
        } else {
            Q dm = (bx.d2a + bx.d2b) / Q(2L);
            d5::Split sp = d5::split_bernstein_axis_f64(bx.B, bx.err, 1);
            stack.push_back({bx.d1a, bx.d1b, bx.d2a, dm, bx.ua, bx.ub, std::move(sp.left), sp.err, bx.depth + 1});
            stack.push_back({bx.d1a, bx.d1b, dm, bx.d2b, bx.ua, bx.ub, std::move(sp.right), sp.err, bx.depth + 1});
        }
    }
    return res;
}

// ---------- Condition (T_b) ----------

double pi7_3_ub_arb_on_u_box(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
                             const Arb& R, const Arb& R_sq, std::optional<double> target_ub) {
    Arb h1 = Arb::from_double(d1) / 2L, h2 = Arb::from_double(d2) / 2L, h3 = Arb::from_double(d3) / 2L;
    Arb a_hi_a = Arb::from_double(a_hi), b_hi_a = Arb::from_double(b_hi), c_hi_a = Arb::from_double(c_hi);
    // Test 1: weighted Cauchy-Schwarz with w = (1, 1, 1)
    Arb den1 = Arb(3L) + Arb(2L) * (a_hi_a + b_hi_a + c_hi_a);
    if (den1 > Arb(0L)) {
        Arb cs1 = py::pow(h1 + h2 + h3, 2L) / den1;
        if (cs1 >= R_sq) return 0.0;
    }
    // Test 2: weighted Cauchy-Schwarz with midpoint dual weights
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
    // Test 3: exact simplex upper bound on the Arb box
    double ub_simp = INF;
    Arb U12 = d5::arb_box(a_lo, a_hi);
    Arb U13 = d5::arb_box(b_lo, b_hi);
    Arb U23 = d5::arb_box(c_lo, c_hi);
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
            Arb denom = Arb(960L) * lam1 * lam2 * lam3 * detG.sqrt();
            if (denom > Arb(0L)) {
                ub_simp = arb_upper_f64(py::pow(Arb::pi(), 2L) * py::pow(Arb::from_double(rem_hi), 5L) / denom);
                if (target_ub && ub_simp <= *target_ub) return ub_simp;
            }
        }
    }
    // Test 4 (fallback): pairwise cap upper bound
    double p12 = Pi7_2_upper_corner_f64(d1, d2, a_hi, R);
    if (p12 == 0.0) return 0.0;
    if (target_ub && p12 <= *target_ub) return p12;
    double p13 = Pi7_2_upper_corner_f64(d1, d3, b_hi, R);
    if (p13 == 0.0) return 0.0;
    if (target_ub && p13 <= *target_ub) return p13;
    double p23 = Pi7_2_upper_corner_f64(d2, d3, c_hi, R);
    if (p23 == 0.0) return 0.0;
    return pymin(pymin(pymin(p12, p13), p23), ub_simp);
}

double legal_threshold_lower(double y_hi, double c_lo) {
    if (!(std::isfinite(y_hi) && std::isfinite(c_lo)) || c_lo <= 0.5) return 2.0;
    Arb y = Arb::from_double(y_hi);
    Arb c = Arb::from_double(c_lo);
    if (!(y / 4L < c)) return 2.0;
    Arb disc = c * c * y * y - y * y + 4L;
    if (!(disc > 0L)) return 2.0;
    Arb root = c * y + disc.sqrt();
    if (!root.is_finite()) return 2.0;
    return pymax(2.0, arb_lower_f64(root));
}

bool check_radial_pocket_on_u_box(double poly_ub, double d_lo, double d_hi, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo,
                                  double c_hi, const Arb& R, const Arb& R_sq, long max_rad_nodes) {
    double target = -poly_ub;
    if (d_lo <= 2.0) {
        double pi_fast = pi7_3_ub_arb_on_u_box(2.0, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
        if (outward_upper_sum({poly_ub, pi_fast}) <= 0.0) return true;
        if (c_hi <= 0.5) return false;
    } else {
        double p1 = pi7_3_ub_arb_on_u_box(d_lo, 2.0, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
        if (outward_upper_sum({poly_ub, p1}) <= 0.0) {
            double p2 = pi7_3_ub_arb_on_u_box(2.0, d_lo, 2.0, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
            if (outward_upper_sum({poly_ub, p2}) <= 0.0) {
                double p3 = pi7_3_ub_arb_on_u_box(2.0, 2.0, d_lo, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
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
        double e1 = pymax(pymax(b.d1a, legal_threshold_lower(b.d2b, a_lo)), legal_threshold_lower(b.d3b, b_lo));
        double e2 = pymax(pymax(b.d2a, legal_threshold_lower(b.d1b, a_lo)), legal_threshold_lower(b.d3b, c_lo));
        double e3 = pymax(pymax(b.d3a, legal_threshold_lower(b.d1b, b_lo)), legal_threshold_lower(b.d2b, c_lo));
        if (e1 > b.d1b || e2 > b.d2b || e3 > b.d3b) continue;
        double pi_ub = pi7_3_ub_arb_on_u_box(e1, e2, e3, a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, R, R_sq, target);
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

TShell build_T_shell(const std::vector<Q>& shells, const std::vector<long>& degs, const std::vector<QT3>& RB_tensors, long b) {
    long n_blk = (long)shells.size();
    TShell out;
    out.d_lo = b == 0 ? Q(2L) : shells[b - 1];
    out.d_hi = shells[b];
    out.umax = Q(1L) - Q(2L) / (out.d_hi * out.d_hi);
    out.umax_box = Q::from_double(arb_upper_f64(frac_to_arb(out.umax)));
    if (out.umax_box < out.umax) throw ValueError("root u-box does not contain the legal domain");
    long deg_b = degs[b];
    for (long j = b; j < n_blk; j++) deg_b = std::max(deg_b, degs[j]);
    out.C_b = QT3(deg_b + 1, deg_b + 1, deg_b + 1);
    for (long j = b; j < n_blk; j++) {
        long dj = degs[j];
        const QT3& Tj = RB_tensors[j];
        for (long p = 0; p <= dj; p++)
            for (long q = 0; q <= dj; q++)
                for (long r = 0; r <= dj; r++)
                    if (!Tj(p, q, r).is_zero()) out.C_b(p, q, r) += Tj(p, q, r);
    }
    return out;
}

static const QT3& g_mono() {
    static const QT3 G = [] {
        QT3 g(3, 3, 3);
        g(0, 0, 0) = Q(1L);
        g(2, 0, 0) = Q(-1L);
        g(0, 2, 0) = Q(-1L);
        g(0, 0, 2) = Q(-1L);
        g(1, 1, 1) = Q(2L);
        return g;
    }();
    return G;
}

TResult verify_T_box(const Arb& R, const Arb& R_sq, const QT3& C_b, const Q& d_lo_fr, const Q& d_hi_fr, const std::array<Q, 6>& box, long b) {
    Q a0 = box[0], a1 = box[1], b0 = box[2], b1 = box[3], c0 = box[4], c1 = box[5];
    double d_lo_f = arb_lower_f64(frac_to_arb(d_lo_fr));
    double d_hi_f = arb_upper_f64(frac_to_arb(d_hi_fr));
    double cs_sum_thresh = arb_lower_f64(py::pow(Arb(4L) + frac_to_arb(d_lo_fr), 2L) / (Arb(8L) * R_sq) - Arb(3L) / Arb(2L));
    double pair_u_thresh = arb_lower_f64(Arb(2L) / R_sq - Arb(1L));
    TResult res;
    res.max_zero_region_ub = -INF;
    if (a0 > b1 || b0 > c1) {
        res.skipped_unsorted_root = true;
        return res;
    }
    auto [B_root, err_root] = d5::tensor3_monomial_to_bernstein_f64_with_err(C_b, frac_to_arb(a0), frac_to_arb(a1), frac_to_arb(b0), frac_to_arb(b1),
                                                                              frac_to_arb(c0), frac_to_arb(c1));
    auto [G_root, gerr_root] = d5::tensor3_monomial_to_bernstein_f64_with_err(g_mono(), frac_to_arb(a0), frac_to_arb(a1), frac_to_arb(b0),
                                                                               frac_to_arb(b1), frac_to_arb(c0), frac_to_arb(c1));
    struct Node { Q a0, a1, b0, b1, c0, c1; T3 B; double err; T3 G; double gerr; long depth; };
    std::vector<Node> stack;
    stack.push_back({a0, a1, b0, b1, c0, c1, std::move(B_root), err_root, std::move(G_root), gerr_root, 0});
    const Q q_20(20L), q_250(1L, 250L), q_350(3L, 50L), q_eps(1L, 10000000000L);
    while (!stack.empty()) {
        Node nd = std::move(stack.back());
        stack.pop_back();
        Q &na0 = nd.a0, &na1 = nd.a1, &nb0 = nd.b0, &nb1 = nd.b1, &nc0 = nd.c0, &nc1 = nd.c1;
        T3& B = nd.B;
        T3& G = nd.G;
        double err = nd.err, gerr = nd.gerr;
        long depth = nd.depth;
        res.boxes++;
        if (na0 > nb1 || nb0 > nc1) continue;
        if (d5::coefficient_upper(G, gerr) < 0.0) continue;
        double poly_ub = d5::coefficient_upper(B, err);
        auto zero_region = [&]() { return py::le(na1, pair_u_thresh) || py::le(na1 + nb1 + nc1, cs_sum_thresh); };
        if (poly_ub <= 0.0 && zero_region()) {
            res.max_zero_region_ub = pymax(res.max_zero_region_ub, poly_ub);
            continue;
        }
        Arb A_iv = frac_to_arb(na0).union_(frac_to_arb(na1));
        Arb B_iv = frac_to_arb(nb0).union_(frac_to_arb(nb1));
        Arb ab_iv = A_iv * B_iv;
        double rad_sq_hi = pymax(0.0, arb_upper_f64((Arb(1L) - A_iv * A_iv) * (Arb(1L) - B_iv * B_iv)));
        Arb rad_hi = Arb::from_double(rad_sq_hi).sqrt();
        double c_psd_lo = arb_lower_f64(ab_iv - rad_hi);
        double c_psd_hi = arb_upper_f64(ab_iv + rad_hi);
        Q cpl = Q::from_double(c_psd_lo), cph = Q::from_double(c_psd_hi);
        Q c_req_lo = nc0;  // max(c0, b0, Fraction(c_psd_lo))
        if (nb0 > c_req_lo) c_req_lo = nb0;
        if (cpl > c_req_lo) c_req_lo = cpl;
        Q c_req_hi = cph < nc1 ? cph : nc1;  // min(c1, Fraction(c_psd_hi))
        if (c_req_lo > c_req_hi) continue;
        bool clipped = false;
        Q cw = nc1 - nc0;
        if (cw > Q(0L) && nc0 < c_req_hi && c_req_hi < nc1 - cw / q_20) {
            auto [t_r, endpoint] = d5::clip_length(nc0, nc1, c_req_hi, true);
            if (t_r < 0.999999) {
                auto cb = d5::clip_bernstein_right_f64(B, err, 2, t_r);
                auto cg = d5::clip_bernstein_right_f64(G, gerr, 2, t_r);
                B = std::move(cb.first); err = cb.second;
                G = std::move(cg.first); gerr = cg.second;
                nc1 = endpoint;
                cw = nc1 - nc0;
                clipped = true;
            }
        }
        if (cw > Q(0L) && nc0 + cw / q_20 < c_req_lo && c_req_lo < nc1) {
            auto [len_l, endpoint] = d5::clip_length(nc0, nc1, c_req_lo, false);
            if (len_l < 0.999999) {
                auto cb = d5::clip_bernstein_left_by_len_f64(B, err, 2, len_l);
                auto cg = d5::clip_bernstein_left_by_len_f64(G, gerr, 2, len_l);
                B = std::move(cb.first); err = cb.second;
                G = std::move(cg.first); gerr = cg.second;
                nc0 = endpoint;
                clipped = true;
            }
        }
        if (clipped) {
            poly_ub = d5::coefficient_upper(B, err);
            if (poly_ub <= 0.0 && zero_region()) {
                res.max_zero_region_ub = pymax(res.max_zero_region_ub, poly_ub);
                continue;
            }
        }
        if (poly_ub < 0.0 && !zero_region()) {
            res.active_pocket_checks++;
            Q wa = na1 - na0, wb = nb1 - nb0, wc = nc1 - nc0;
            Q wmax = wa;  // max(a1 - a0, b1 - b0, c1 - c0)
            if (wb > wmax) wmax = wb;
            if (wc > wmax) wmax = wc;
            long max_rad = wmax <= q_250 ? 1500 : (wmax <= q_350 ? 250 : 25);
            if (check_radial_pocket_on_u_box(poly_ub, d_lo_f, d_hi_f, directed_float(na0, false), directed_float(na1, true), directed_float(nb0, false),
                                             directed_float(nb1, true), directed_float(nc0, false), directed_float(nc1, true), R, R_sq, max_rad)) {
                res.pocket_closed++;
                continue;
            }
        }
        if (poly_ub > 0.0) {
            const std::pair<int, const Q*> as[2] = {{0, &na0}, {-1, &na1}};
            const std::pair<int, const Q*> bs[2] = {{0, &nb0}, {-1, &nb1}};
            const std::pair<int, const Q*> cs[2] = {{0, &nc0}, {-1, &nc1}};
            for (const auto& [ia, av] : as)
                for (const auto& [ib, bv] : bs)
                    for (const auto& [ic, cv] : cs) {
                        int i = ia < 0 ? B.n[0] - 1 : ia, j = ib < 0 ? B.n[1] - 1 : ib, k = ic < 0 ? B.n[2] - 1 : ic;
                        if (*av <= *bv && *bv <= *cv && d5::coefficient_lower(B(i, j, k), err) > 1e-12) {
                            Q det_v = Q(1L) - *av * *av - *bv * *bv - *cv * *cv + Q(2L) * *av * *bv * *cv;
                            if (det_v > q_eps)
                                throw ValueError("Condition (T_" + std::to_string(b) + ") FAILED at PSD vertex (" + py::format_f(av->to_double(), 6) + "," +
                                                 py::format_f(bv->to_double(), 6) + "," + py::format_f(cv->to_double(), 6) +
                                                 "): val=" + py::format_e(B(i, j, k), 3) + " > 0");
                        }
                    }
        }
        if (depth >= 60)
            throw ValueError("Condition (T_" + std::to_string(b) + ") FAILED on box [" + py::format_f(na0.to_double(), 9) + "," +
                             py::format_f(na1.to_double(), 9) + "]x[" + py::format_f(nb0.to_double(), 9) + "," + py::format_f(nb1.to_double(), 9) +
                             "]x[" + py::format_f(nc0.to_double(), 9) + "," + py::format_f(nc1.to_double(), 9) + "]: poly_ub=" +
                             py::format_e(poly_ub, 3));
        Q wa = na1 - na0, wb = nb1 - nb0, wc = nc1 - nc0;
        if (wa >= wb && wa >= wc) {
            Q am = (na0 + na1) / Q(2L);
            d5::Split sb = d5::split_bernstein_axis_f64(B, err, 0);
            d5::Split sg = d5::split_bernstein_axis_f64(G, gerr, 0);
            stack.push_back({na0, am, nb0, nb1, nc0, nc1, std::move(sb.left), sb.err, std::move(sg.left), sg.err, depth + 1});
            stack.push_back({am, na1, nb0, nb1, nc0, nc1, std::move(sb.right), sb.err, std::move(sg.right), sg.err, depth + 1});
        } else if (wb >= wc) {
            Q bm = (nb0 + nb1) / Q(2L);
            d5::Split sb = d5::split_bernstein_axis_f64(B, err, 1);
            d5::Split sg = d5::split_bernstein_axis_f64(G, gerr, 1);
            stack.push_back({na0, na1, nb0, bm, nc0, nc1, std::move(sb.left), sb.err, std::move(sg.left), sg.err, depth + 1});
            stack.push_back({na0, na1, bm, nb1, nc0, nc1, std::move(sb.right), sb.err, std::move(sg.right), sg.err, depth + 1});
        } else {
            Q cm = (nc0 + nc1) / Q(2L);
            d5::Split sb = d5::split_bernstein_axis_f64(B, err, 2);
            d5::Split sg = d5::split_bernstein_axis_f64(G, gerr, 2);
            stack.push_back({na0, na1, nb0, nb1, nc0, cm, std::move(sb.left), sb.err, std::move(sg.left), sg.err, depth + 1});
            stack.push_back({na0, na1, nb0, nb1, cm, nc1, std::move(sb.right), sb.err, std::move(sg.right), sg.err, depth + 1});
        }
    }
    return res;
}

// ---------- Certificate parsing ----------

static const js::Value& get_or_null(const js::Value& d, std::string_view k) {
    static const js::Value none;
    const js::Value* p = d.get(std::string(k));
    return p ? *p : none;
}

// parse_pos_int for values of any size: Python ints do not overflow, so a huge positive value is returned as a
// number larger than every degree bound (the "unsupported degree" check then rejects it, as in Python) and a huge
// negative value is rejected with Python's own message.
static long pos_int(const js::Value& val, const std::string& name, bool allow_zero = false) {
    if (val.is_int() && val.num.size() > 18) {
        if (val.num[0] == '-') throw ValueError(name + ": expected >" + (allow_zero ? "= 0" : " 0") + ", got " + val.num);
        return 1L << 40;
    }
    return d5::parse_pos_int(val, name, allow_zero);
}

static std::string py_repr_value(const js::Value& v) {
    if (v.is_str()) return js::py_repr_str(v.s);
    if (v.is_float()) return py::float_repr(v.f);
    if (v.is_bool()) return v.b ? "True" : "False";
    if (v.is_null()) return "None";
    return js::dump(v);
}

// First floating-point literal of a JSON text in document order (outside strings), or "".
// json.loads(..., parse_float=no_float) raises ValueError on it. The text has already parsed.
static std::string first_float_literal(const std::string& s) {
    size_t i = 0, n = s.size();
    while (i < n) {
        char ch = s[i];
        if (ch == '"') {
            i++;
            while (i < n && s[i] != '"') i += (s[i] == '\\') ? 2 : 1;
            i++;
        } else if (ch == '-' || (ch >= '0' && ch <= '9')) {
            size_t j = i;
            if (s[j] == '-') j++;
            while (j < n && s[j] >= '0' && s[j] <= '9') j++;
            bool isfloat = false;
            if (j + 1 < n && s[j] == '.' && s[j + 1] >= '0' && s[j + 1] <= '9') {
                isfloat = true;
                j++;
                while (j < n && s[j] >= '0' && s[j] <= '9') j++;
            }
            if (j < n && (s[j] == 'e' || s[j] == 'E')) {
                size_t k = j + 1;
                if (k < n && (s[k] == '+' || s[k] == '-')) k++;
                if (k < n && s[k] >= '0' && s[k] <= '9') {
                    isfloat = true;
                    while (k < n && s[k] >= '0' && s[k] <= '9') k++;
                    j = k;
                }
            }
            if (isfloat) return s.substr(i, j - i);
            i = j > i ? j : i + 1;
        } else {
            i++;
        }
    }
    return "";
}

js::Value load_certificate_json(const std::string& payload) {
    js::ParseOptions po;
    po.reject_duplicate_keys = true;
    po.duplicate_message = "duplicate JSON field";
    po.duplicate_formatter = [](const std::string&) { return std::string("duplicate JSON field"); };
    po.reject_constants = true;
    po.constant_formatter = [](const std::string& token) { return "floating-point literal '" + token + "' not allowed"; };
    // json.loads(path.read_bytes(), ...): the bytes form (a UTF-8 BOM is dropped, as Python does)
    js::Value data = js::parse_bytes(payload, po);
    std::string lit = first_float_literal(payload);
    if (!lit.empty()) throw ValueError("floating-point literal '" + lit + "' not allowed");
    return data;
}

Cert parse_certificate(const std::string& cert_path) {
    Cert out;
    out.path = util::resolve(cert_path);
    std::string payload = util::read_file(out.path);
    out.sha256 = util::sha256_hex(payload);
    js::Value data = load_certificate_json(payload);
    if (!data.is_object()) throw ValueError("Certificate JSON root must be an object");
    const js::Value& ctype = get_or_null(data, "certificate_type");
    if (!(ctype.is_str() && ctype.s == CERT_TYPE)) throw ValueError("Unsupported certificate_type: " + py_repr_value(ctype));
    if (pos_int(get_or_null(data, "dimension"), "dimension") != 7) throw ValueError("dimension must be 7");
    out.R_sq = d5::parse_rat(get_or_null(data, "R_sq"), "R_sq");
    if (!(Q(3L, 2L) < out.R_sq && out.R_sq < Q(2L, 1L))) throw ValueError("R_sq must lie in (3/2, 2), got " + out.R_sq.str());
    const js::Value& raw_shells = get_or_null(data, "shells");
    if (!raw_shells.is_array() || raw_shells.arr.empty()) throw ValueError("shells must be a non-empty list");
    for (size_t i = 0; i < raw_shells.arr.size(); i++) out.shells.push_back(d5::parse_rat(raw_shells.arr[i], "shells[" + std::to_string(i) + "]"));
    if (out.shells[0] <= Q(2L)) throw ValueError("shells[0] must be > 2");
    for (size_t i = 0; i + 1 < out.shells.size(); i++)
        if (out.shells[i] >= out.shells[i + 1]) throw ValueError("shells must be strictly increasing");
    Q d3_sq_exact = Q(12L, 1L) - Q(4L, 1L) / (out.R_sq - Q(1L));
    if (out.shells.back() * out.shells.back() < d3_sq_exact)
        throw ValueError("Outer shell^2 " + out.shells.back().pow(2).str() + " < d3^2 = " + d3_sq_exact.str());
    if (out.shells.back() * out.shells.back() >= Q(4L) * out.R_sq) throw ValueError("Outer shell must be < 2R");
    out.d_end_basis = d5::parse_rat(get_or_null(data, "d_end_basis"), "d_end_basis");
    if (out.d_end_basis <= Q(0L) || out.d_end_basis * out.d_end_basis < Q(4L) * out.R_sq) throw ValueError("d_end_basis must be >= 2R");
    if (out.d_end_basis * out.d_end_basis >= Q(8L)) throw ValueError("d_end_basis must be < 2 sqrt 2");
    long n_blk = (long)out.shells.size();
    const js::Value& raw_degs = get_or_null(data, "degs");
    if (!raw_degs.is_array() || (long)raw_degs.arr.size() != n_blk) throw ValueError("degs must match len(shells)");
    for (size_t i = 0; i < raw_degs.arr.size(); i++) out.degs.push_back(pos_int(raw_degs.arr[i], "degs[" + std::to_string(i) + "]", true));
    out.D = pos_int(get_or_null(data, "D"), "D", true);
    const js::Value& raw_rs = get_or_null(data, "rs");
    if (!raw_rs.is_array() || (long)raw_rs.arr.size() != n_blk + 1) throw ValueError("rs must have length len(shells) + 1");
    for (size_t i = 0; i < raw_rs.arr.size(); i++) out.rs.push_back(pos_int(raw_rs.arr[i], "rs[" + std::to_string(i) + "]"));
    long max_rs = *std::max_element(out.rs.begin(), out.rs.end());
    long max_degs = *std::max_element(out.degs.begin(), out.degs.end());
    if (std::max(std::max(out.D, max_degs), std::max(max_rs - 1, 7L)) > 40) throw ValueError("unsupported degree");
    long r_tot = 0;
    for (long r : out.rs) r_tot += r;
    out.M0 = d5::parse_sym_matrix(get_or_null(data, "M0"), r_tot + 1, "M0");
    const js::Value& raw_As = get_or_null(data, "As");
    if (!raw_As.is_array() || (long)raw_As.arr.size() != out.D + 1) throw ValueError("As must have length D+1=" + std::to_string(out.D + 1));
    for (long k = 0; k <= out.D; k++) out.As.push_back(d5::parse_sym_matrix(raw_As.arr[k], r_tot, "As[" + std::to_string(k) + "]"));
    for (long i = 0; i < r_tot; i++)
        for (long j = 0; j < r_tot; j++)
            if (out.As[0][i][j] != out.M0[i][j]) throw ValueError("As[0] != M0[:r,:r] at (" + std::to_string(i) + "," + std::to_string(j) + ")");
    for (long i = 0; i < r_tot; i++) out.z.push_back(out.M0[i][r_tot]);
    out.t = out.M0[r_tot][r_tot];
    const js::Value& raw_Bs = get_or_null(data, "Bs");
    if (!raw_Bs.is_array() || (long)raw_Bs.arr.size() != n_blk) throw ValueError("Bs must have length " + std::to_string(n_blk));
    for (long j = 0; j < n_blk; j++) {
        const js::Value& blk_raw = raw_Bs.arr[j];
        if (!blk_raw.is_array() || (long)blk_raw.arr.size() != out.degs[j] + 1)
            throw ValueError("Bs[" + std::to_string(j) + "] must have length " + std::to_string(out.degs[j] + 1));
        Block blk;
        for (long k = 0; k <= out.degs[j]; k++)
            blk.push_back(d5::parse_sym_matrix(blk_raw.arr[k], out.degs[j] + 1 - k, "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]"));
        out.Bs.push_back(std::move(blk));
    }
    out.claimed_U7 = d5::parse_rat(get_or_null(data, "claimed_U7_bound"), "claimed_U7_bound");
    out.claimed_dens = d5::parse_rat(get_or_null(data, "claimed_density_bound"), "claimed_density_bound");
    const js::Value& raw_claim = get_or_null(data, "claimed_U7_bound");
    if (out.t / Q(2L) != out.claimed_U7 || !(raw_claim.is_str() && raw_claim.s == out.claimed_U7.str()))
        throw ValueError("claimed_U7_bound must be canonical and equal to t/2");
    out.data = std::move(data);
    return out;
}

std::pair<Arb, Arb> density_check(const Q& R_sq_fr, const Q& cap, const Q& claim) {
    Arb R_arb = frac_to_arb(R_sq_fr).sqrt();
    Arb cell = V7_arb(R_arb) - frac_to_arb(cap);
    if (!(cell > Arb(0L))) throw ValueError("Non-positive truncated cell volume lower bound");
    Arb density = V7_arb(Arb(1L)) / cell;
    if (!(density < frac_to_arb(claim))) throw ValueError("Arb density " + density.str() + " is NOT strictly below claimed " + claim.str());
    return {cell, density};
}

// ---------- Components (exact partition of every P and T root domain) ----------

std::vector<Comp> component_list(const Cert& cert, long n_pd, long n_pu, long n_t) {
    std::vector<Comp> comps;
    long nseg = (long)cert.shells.size() + 1;
    for (long s1 = 0; s1 < nseg; s1++)
        for (long s2 = s1; s2 < nseg; s2++)
            for (long i1 = 0; i1 < n_pd; i1++)
                for (long i2 = 0; i2 < n_pd; i2++)
                    for (long iu = 0; iu < n_pu; iu++) comps.push_back(Comp{'P', {s1, s2, i1, i2, iu}});
    for (long b = 0; b < (long)cert.shells.size(); b++)
        for (long ia = 0; ia < n_t; ia++)
            for (long ib = 0; ib < n_t; ib++)
                for (long ic = 0; ic < n_t; ic++) comps.push_back(Comp{'T', {b, ia, ib, ic}});
    return comps;
}

js::Value comp_json(const Comp& c) {
    js::Value a = js::Value::array();
    a.push(js::Value::str(std::string(1, c.kind)));
    for (long x : c.idx) a.push(js::Value::integer(x));
    return a;
}
std::string comp_list_repr(const Comp& c) {
    std::string s = std::string("['") + c.kind + "'";
    for (long x : c.idx) s += ", " + std::to_string(x);
    return s + "]";
}
std::string comp_tuple_repr(const Comp& c) {
    std::string s = std::string("('") + c.kind + "'";
    for (long x : c.idx) s += ", " + std::to_string(x);
    return s + ")";
}
std::string comp_file_name(const Comp& c) {
    std::string s(1, c.kind);
    for (long x : c.idx) s += "_" + std::to_string(x);
    return s + ".json";
}

std::string verifier_sha256_now() { return verifier_identity(); }

void init_context(Context& ctx, const std::string& cert_path, long n_pd, long n_pu, long n_t) {
    d5::check_runtime_binary64_arrays();
    require_no_ndebug();
    Cert cert = parse_certificate(cert_path);
    Arb R_sq_arb = frac_to_arb(cert.R_sq);
    ctx.H_Bs.clear();
    ctx.c_Bs.clear();
    ctx.RB.clear();
    for (size_t j = 0; j < cert.shells.size(); j++) {
        auto [Hj, cj] = d5::build_HB_poly_rat(cert.Bs[j], cert.degs[j]);
        ctx.H_Bs.push_back(Hj);
        ctx.c_Bs.push_back(cj);
    }
    for (size_t j = 0; j < cert.shells.size(); j++) ctx.RB.push_back(build_RB_monomial_3d(cert.Bs[j], cert.degs[j]));
    ctx.R = R_sq_arb.sqrt();
    ctx.R_sq = R_sq_arb;
    ctx.n_pd = n_pd;
    ctx.n_pu = n_pu;
    ctx.n_t = n_t;
    ctx.P_rects.clear();
    ctx.T_shells.clear();
    ctx.verifier_sha256 = verifier_sha256_now();
    ctx.cert = std::move(cert);
}

static const PRect& p_rect(Context& ctx, long s1, long s2) {
    auto key = std::make_pair(s1, s2);
    auto it = ctx.P_rects.find(key);
    if (it == ctx.P_rects.end()) {
        const Cert& cert = ctx.cert;
        it = ctx.P_rects.emplace(key, build_P_rect(ctx.R, cert.shells, cert.d_end_basis, cert.rs, cert.D, cert.As, ctx.H_Bs, s1, s2)).first;
    }
    return it->second;
}

static const TShell& t_shell(Context& ctx, long b) {
    auto it = ctx.T_shells.find(b);
    if (it == ctx.T_shells.end()) it = ctx.T_shells.emplace(b, build_T_shell(ctx.cert.shells, ctx.cert.degs, ctx.RB, b)).first;
    return it->second;
}

std::array<Q, 6> component_box(Context& ctx, const Comp& comp) {
    if (comp.kind == 'P') {
        const PRect& pr = p_rect(ctx, comp.idx[0], comp.idx[1]);
        auto d1s = split_interval(pr.root[0], pr.root[1], ctx.n_pd)[comp.idx[2]];
        auto d2s = split_interval(pr.root[2], pr.root[3], ctx.n_pd)[comp.idx[3]];
        auto us = split_interval(pr.root[4], pr.root[5], ctx.n_pu)[comp.idx[4]];
        return {d1s.first, d1s.second, d2s.first, d2s.second, us.first, us.second};
    }
    const TShell& ts = t_shell(ctx, comp.idx[0]);
    auto parts = split_interval(Q(-1L), ts.umax_box, ctx.n_t);
    return {parts[comp.idx[1]].first, parts[comp.idx[1]].second, parts[comp.idx[2]].first,
            parts[comp.idx[2]].second, parts[comp.idx[3]].first, parts[comp.idx[3]].second};
}

js::Value run_component(Context& ctx, const Comp& comp) {
    double t0 = util::now();
    d5::check_runtime_binary64_arrays();
    std::array<Q, 6> box = component_box(ctx, comp);
    js::Value res = js::Value::object();
    if (comp.kind == 'P') {
        const PRect& pr = p_rect(ctx, comp.idx[0], comp.idx[1]);
        PResult r = verify_P_box(ctx.R, pr.C, box, comp.idx[0], comp.idx[1]);
        res.set("boxes", js::Value::integer(r.boxes));
        res.set("max_ub", js::Value::real(r.max_ub));
        res.set("mvt_closed", js::Value::integer(r.mvt_closed));
    } else if (comp.kind == 'T') {
        const TShell& ts = t_shell(ctx, comp.idx[0]);
        TResult r = verify_T_box(ctx.R, ctx.R_sq, ts.C_b, ts.d_lo, ts.d_hi, box, comp.idx[0]);
        res.set("boxes", js::Value::integer(r.boxes));
        res.set("active_pocket_checks", js::Value::integer(r.active_pocket_checks));
        res.set("pocket_closed", js::Value::integer(r.pocket_closed));
        res.set("max_zero_region_ub", js::Value::real(r.max_zero_region_ub));
        res.set("skipped_unsorted_root", js::Value::boolean(r.skipped_unsorted_root));
    } else {
        throw ValueError("unknown component");
    }
    d5::check_runtime_binary64_arrays();
    js::Value rec = js::Value::object();
    rec.set("component", comp_json(comp));
    js::Value bx = js::Value::array();
    for (const auto& x : box) bx.push(js::Value::str(x.str()));
    rec.set("box", bx);
    rec.set("status", js::Value::str("PASS"));
    for (size_t i = 0; i < res.keys.size(); i++) rec.set(res.keys[i], res.vals[i]);
    rec.set("seconds", js::Value::real(util::now() - t0));
    rec.set("worker_certificate_sha256", js::Value::str(ctx.cert.sha256));
    rec.set("worker_verifier_sha256", js::Value::str(ctx.verifier_sha256));
    return rec;
}

// ---------- Worker processes (the analog of multiprocessing.Pool with imap_unordered) ----------

static bool write_all(int fd, const void* buf, size_t n) {
    const char* p = (const char*)buf;
    while (n > 0) {
        ssize_t w = ::write(fd, p, n);
        if (w < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        p += w;
        n -= (size_t)w;
    }
    return true;
}
static bool read_all(int fd, void* buf, size_t n) {
    char* p = (char*)buf;
    while (n > 0) {
        ssize_t r = ::read(fd, p, n);
        if (r < 0) {
            if (errno == EINTR) continue;
            return false;
        }
        if (r == 0) return false;
        p += r;
        n -= (size_t)r;
    }
    return true;
}

// A failed component is reported as a FAIL record, as _pool_run does for any Exception.
static js::Value fail_record(const Comp& comp, const std::string& type, const std::string& what) {
    js::Value rec = js::Value::object();
    rec.set("component", comp_json(comp));
    rec.set("status", js::Value::str("FAIL"));
    rec.set("error", js::Value::str(type + ": " + what));
    return rec;
}

static js::Value pool_run(Context& ctx, const Comp& comp) {
    try {
        return run_component(ctx, comp);
    } catch (const py::Exception& e) {
        return fail_record(comp, short_type_name(e.type_name()), e.what());
    } catch (const std::exception& e) {
        return fail_record(comp, "Exception", e.what());
    }
}

struct Worker {
    pid_t pid = -1;
    int to_child = -1, from_child = -1;
    long task = -1;
    std::string buf;
};

static void pool_stop(std::vector<Worker>& ws, bool kill_children) {
    for (auto& w : ws) {
        if (w.to_child >= 0) { ::close(w.to_child); w.to_child = -1; }
        if (w.from_child >= 0) { ::close(w.from_child); w.from_child = -1; }
        if (kill_children && w.pid > 0) ::kill(w.pid, SIGTERM);
    }
    for (auto& w : ws)
        if (w.pid > 0) {
            int st = 0;
            while (::waitpid(w.pid, &st, 0) < 0 && errno == EINTR) {}
            w.pid = -1;
        }
}

// Runs `todo` on `jobs` forked workers; every result record goes to on_result in completion order.
static void run_pool(Context& parent_ctx, const std::string& cert_path, const std::vector<Comp>& todo, long jobs,
                     const std::function<void(const js::Value&)>& on_result) {
    std::fflush(nullptr);
    ::signal(SIGPIPE, SIG_IGN);  // a dead worker is reported through the pipe, not by a signal
    long nw = std::min<long>(jobs, (long)todo.size());
    std::vector<Worker> ws((size_t)nw);
    for (long w = 0; w < nw; w++) {
        int down[2], up[2];
        if (::pipe(down) != 0 || ::pipe(up) != 0) throw py::RuntimeError("pipe failed");
        pid_t pid = ::fork();
        if (pid < 0) throw py::RuntimeError("fork failed");
        if (pid == 0) {
            // worker: close the parent's ends of every pipe made so far, then serve tasks.
            ::close(down[1]);
            ::close(up[0]);
            for (long k = 0; k < w; k++) {
                if (ws[k].to_child >= 0) ::close(ws[k].to_child);
                if (ws[k].from_child >= 0) ::close(ws[k].from_child);
            }
            // _init_context of a worker: its own reads of the certificate and the verifier source.
            Context ctx = std::move(parent_ctx);
            std::string init_error;
            try {
                d5::check_runtime_binary64_arrays();
                require_no_ndebug();
                ctx.cert.sha256 = util::sha256_file(util::resolve(cert_path));
                ctx.verifier_sha256 = verifier_sha256_now();
            } catch (const std::exception& e) {
                init_error = e.what();
            }
            for (;;) {
                uint64_t idx;
                if (!read_all(down[0], &idx, sizeof idx)) ::_exit(0);
                js::Value rec = init_error.empty() ? pool_run(ctx, todo[idx]) : fail_record(todo[idx], "ValueError", init_error);
                std::string payload = js::dump(rec);
                uint64_t len = payload.size();
                if (!write_all(up[1], &len, sizeof len) || !write_all(up[1], payload.data(), payload.size())) ::_exit(1);
            }
        }
        ::close(down[0]);
        ::close(up[1]);
        ws[w].pid = pid;
        ws[w].to_child = down[1];
        ws[w].from_child = up[0];
    }
    long next = 0, done = 0, total = (long)todo.size();
    auto assign = [&](Worker& w) {
        if (next < total) {
            uint64_t idx = (uint64_t)next++;
            w.task = (long)idx;
            if (!write_all(w.to_child, &idx, sizeof idx)) throw py::RuntimeError("worker pipe closed");
        } else {
            w.task = -1;
            ::close(w.to_child);
            w.to_child = -1;
        }
    };
    try {
        for (auto& w : ws) assign(w);
        while (done < total) {
            std::vector<pollfd> fds;
            std::vector<Worker*> who;
            for (auto& w : ws)
                if (w.from_child >= 0) { fds.push_back({w.from_child, POLLIN, 0}); who.push_back(&w); }
            if (fds.empty()) throw py::RuntimeError("no worker left with results outstanding");
            int pr = ::poll(fds.data(), (nfds_t)fds.size(), -1);
            if (pr < 0) {
                if (errno == EINTR) continue;
                throw py::RuntimeError("poll failed");
            }
            for (size_t k = 0; k < fds.size(); k++) {
                if (!(fds[k].revents & (POLLIN | POLLHUP | POLLERR))) continue;
                Worker& w = *who[k];
                char tmp[65536];
                ssize_t r = ::read(w.from_child, tmp, sizeof tmp);
                if (r < 0) {
                    if (errno == EINTR) continue;
                    throw py::RuntimeError("worker read failed");
                }
                if (r == 0) {
                    if (w.task >= 0) throw py::RuntimeError("a worker process died while running component " + comp_list_repr(todo[w.task]));
                    ::close(w.from_child);
                    w.from_child = -1;
                    continue;
                }
                w.buf.append(tmp, (size_t)r);
                while (w.buf.size() >= 8) {
                    uint64_t len;
                    std::memcpy(&len, w.buf.data(), 8);
                    if (w.buf.size() < 8 + len) break;
                    std::string payload = w.buf.substr(8, len);
                    w.buf.erase(0, 8 + len);
                    js::Value rec = js::parse(payload);
                    done++;
                    assign(w);
                    on_result(rec);
                }
            }
        }
    } catch (...) {
        pool_stop(ws, true);
        throw;
    }
    pool_stop(ws, false);
}

// ---------- Top-level driver ----------

static std::string py_list_repr_ints(const std::vector<long>& v) {
    std::string s = "[";
    for (size_t i = 0; i < v.size(); i++) s += (i ? ", " : "") + std::to_string(v[i]);
    return s + "]";
}

static bool value_equal_or_missing(const js::Value* a, const js::Value& b) {
    static const js::Value none;
    return js::equal(a ? *a : none, b);
}

js::Value verify_certificate(const std::string& cert_path, const VerifyOptions& opt) {
    double t0 = util::now();
    d5::check_runtime_binary64_arrays();
    require_no_ndebug();
    long jobs = opt.jobs, n_pd = opt.n_pd, n_pu = opt.n_pu, n_t = opt.n_t;
    if (!(1 <= n_pd && n_pd <= 64 && 1 <= n_pu && n_pu <= 256 && 1 <= n_t && n_t <= 32 && 1 <= jobs && jobs <= 16))
        throw ValueError("invalid partition or job parameters");
    std::string verifier_sha256 = verifier_sha256_now();
    Cert cert = parse_certificate(cert_path);
    // Density first (cheap); then PSD, D, P, T.
    auto [cell_vol_lb, dens_arb] = density_check(cert.R_sq, cert.t / Q(2L), cert.claimed_dens);
    double t_psd = util::now();
    d5::exact_ldlt_psd(cert.M0, "M0");
    for (long k = 1; k <= cert.D; k++) d5::exact_ldlt_psd(cert.As[k], "As[" + std::to_string(k) + "]");
    long n_bs = 0;
    for (size_t j = 0; j < cert.shells.size(); j++)
        for (long k = 0; k <= cert.degs[j]; k++) {
            d5::exact_ldlt_psd(cert.Bs[j][k], "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]");
        }
    for (long d : cert.degs) n_bs += d + 1;
    double psd_time = util::now() - t_psd;
    if (opt.verbose)
        std::printf("[1/5] Exact rational LDL^T PSD PASSED for M0, %ld As, %ld Bs (%.2fs)\n", cert.D, n_bs, psd_time), std::fflush(stdout);
    Context ctx;
    init_context(ctx, cert_path, n_pd, n_pu, n_t);
    if (ctx.cert.sha256 != cert.sha256) throw ValueError("certificate changed during verification");
    Arb R_arb = ctx.R;
    double t_d = util::now();
    js::Value res_D = verify_condition_D(R_arb, cert.shells, cert.d_end_basis, cert.rs, cert.As, cert.z, ctx.c_Bs);
    double d_time = util::now() - t_d;
    if (opt.verbose)
        std::printf("[2/5] Condition (D) PASSED (boxes=%lld, max_ub=%s, %.2fs)\n", res_D.at("boxes").as_i64(),
                    py::format_e(res_D.at("max_upper_bound").f, 3).c_str(), d_time), std::fflush(stdout);

    std::vector<Comp> comps = component_list(cert, n_pd, n_pu, n_t);
    std::map<std::string, js::Value> results;  // key: canonical component text
    auto key_of = [](const Comp& c) { return js::dump(comp_json(c)); };
    js::Value stamp = js::Value::object();
    stamp.set("certificate_sha256", js::Value::str(cert.sha256));
    stamp.set("verifier_sha256", js::Value::str(verifier_sha256));
    js::Value part = js::Value::object();
    part.set("n_pd", js::Value::integer(n_pd));
    part.set("n_pu", js::Value::integer(n_pu));
    part.set("n_t", js::Value::integer(n_t));
    stamp.set("partition", part);
    // Verifier identities whose records this run may reuse and that workers may carry: this
    // source and, on request, the files named by foreign_verifier_sha256.
    std::set<std::string> accepted{verifier_sha256};
    for (const auto& h : opt.foreign_verifier_sha256) accepted.insert(h);
    std::string comp_dir;
    if (opt.have_out) {
        comp_dir = util::join(opt.out_dir, "components");
        util::mkdirs(comp_dir);
        std::vector<std::string> existing;
        for (const auto& name : util::list_dir(comp_dir))
            if (name.size() >= 5 && name.compare(name.size() - 5, 5, ".json") == 0) existing.push_back(name);
        if (!existing.empty() && !opt.resume) throw ValueError("component directory not empty; use a fresh --out or --resume");
        for (const auto& name : existing) {
            const std::string bytes = util::read_file(util::join(comp_dir, name));
            js::Value rec = js::parse(bytes);
            if (!rec.is_object()) throw py::TypeError("record is not an object");
            const js::Value* rv = rec.get("verifier_sha256");
            bool stamp_ok = value_equal_or_missing(rec.get("certificate_sha256"), stamp.at("certificate_sha256")) &&
                            value_equal_or_missing(rec.get("partition"), stamp.at("partition")) && rv && rv->is_str() && accepted.count(rv->s);
            const js::Value* st = rec.get("status");
            if (stamp_ok && rv->s != verifier_sha256) {
                auto shipped = shipped_components.find(name);
                stamp_ok = shipped != shipped_components.end() && util::sha256_hex(bytes) == shipped->second;
            }
            if (stamp_ok && st && st->is_str() && st->s == "PASS") results[js::dump(rec.at("component"))] = rec;
        }
    }
    std::vector<Comp> todo;
    for (const auto& c : comps)
        if (!results.count(key_of(c))) todo.push_back(c);
    if (opt.verbose)
        std::printf("      components: %zu total, %zu reused from checkpoints, %zu to run, jobs=%ld\n", comps.size(), results.size(), todo.size(), jobs),
            std::fflush(stdout);

    auto record = [&](js::Value rec) {
        const js::Value* st = rec.get("status");
        if (!(st && st->is_str() && st->s == "PASS")) {
            const js::Value* c = rec.get("component");
            const js::Value* e = rec.get("error");
            std::string cs = c ? [&] {  // Python list repr of the component
                std::string s = "[";
                for (size_t i = 0; i < c->arr.size(); i++) s += (i ? ", " : "") + py_repr_value(c->arr[i]);
                return s + "]";
            }() : "None";
            throw ValueError("component " + cs + " FAILED: " + (e ? (e->is_str() ? e->s : js::dump(*e)) : std::string("None")));
        }
        const js::Value* wc = rec.get("worker_certificate_sha256");
        const js::Value* wv = rec.get("worker_verifier_sha256");
        if (!(wc && wc->is_str() && wc->s == cert.sha256 && wv && wv->is_str() && wv->s == verifier_sha256))
            throw ValueError("component " + js::dump(rec.at("component")) + " ran on a different certificate or verifier file");
        for (size_t i = 0; i < stamp.keys.size(); i++) rec.set(stamp.keys[i], stamp.vals[i]);
        results[js::dump(rec.at("component"))] = rec;
        if (!comp_dir.empty()) {
            std::string name;
            const js::Value& cv = rec.at("component");
            for (size_t i = 0; i < cv.arr.size(); i++) name += (i ? "_" : "") + (cv.arr[i].is_str() ? cv.arr[i].s : cv.arr[i].num);
            js::DumpOptions d;
            d.indent = 1;
            util::write_atomic(util::join(comp_dir, name + ".json"), js::dump(rec, d));
        }
        if (opt.verbose) {
            std::string cs = "[";
            const js::Value& cv = rec.at("component");
            for (size_t i = 0; i < cv.arr.size(); i++) cs += (i ? ", " : "") + py_repr_value(cv.arr[i]);
            cs += "]";
            std::printf("      [%zu/%zu] %s boxes=%s %.1fs (elapsed %.0fs)\n", results.size(), comps.size(), cs.c_str(), rec.at("boxes").num.c_str(),
                        rec.at("seconds").as_double(), util::now() - t0);
            std::fflush(stdout);
        }
    };

    double t_pt = util::now();
    if (jobs == 1) {
        for (const auto& c : todo) record(pool_run(ctx, c));
    } else if (!todo.empty()) {
        run_pool(ctx, cert_path, todo, jobs, record);
    }
    double pt_time = util::now() - t_pt;
    // Completeness: every component of the exact partition passed, under this certificate and verifier.
    for (const auto& c : comps) {
        auto it = results.find(key_of(c));
        const js::Value* rec = it == results.end() ? nullptr : &it->second;
        auto stamp_equal = [&](const js::Value& r) {
            const js::Value* rv = r.get("verifier_sha256");
            return value_equal_or_missing(r.get("certificate_sha256"), stamp.at("certificate_sha256")) &&
                   value_equal_or_missing(r.get("partition"), stamp.at("partition")) && rv && rv->is_str() && accepted.count(rv->s);
        };
        const js::Value* st = rec ? rec->get("status") : nullptr;
        if (!rec || !(st && st->is_str() && st->s == "PASS") || !stamp_equal(*rec))
            throw ValueError("component " + comp_tuple_repr(c) + " missing or not passed");
        const js::Value* wc = rec->get("worker_certificate_sha256");
        const js::Value* wv = rec->get("worker_verifier_sha256");
        const js::Value* rv = rec->get("verifier_sha256");
        if (!(wc && wc->is_str() && wc->s == cert.sha256 && wv && wv->is_str() && rv && wv->s == rv->s))
            throw ValueError("component " + comp_tuple_repr(c) + " ran on a different certificate or verifier file");
        std::array<Q, 6> box = component_box(ctx, c);
        js::Value want = js::Value::array();
        for (const auto& x : box) want.push(js::Value::str(x.str()));
        const js::Value* rb = rec->get("box");
        if (!(rb && js::equal(*rb, want))) throw ValueError("component " + comp_tuple_repr(c) + " record box differs from the partition");
        const js::Value* bx = rec->get("boxes");
        if (!(bx && bx->is_int() && bx->as_i64() >= 0)) throw ValueError("component " + comp_tuple_repr(c) + " has an invalid box count");
    }
    long p_boxes = 0, t_boxes = 0;
    std::vector<long> t_by_shell(cert.shells.size(), 0);
    for (const auto& c : comps) {
        long b = results.at(key_of(c)).at("boxes").as_i64();
        if (c.kind == 'P') p_boxes += b;
        else {
            t_boxes += b;
            t_by_shell[c.idx[0]] += b;
        }
    }
    if (opt.verbose) {
        std::printf("[3/5] Condition (P) PASSED (boxes=%ld)\n", p_boxes);
        std::printf("[4/5] Condition (T) PASSED (boxes=%ld, by shell %s; P+T %.0fs)\n", t_boxes, py_list_repr_ints(t_by_shell).c_str(), pt_time);
        std::fflush(stdout);
    }
    d5::check_runtime_binary64_arrays();
    double total_time = util::now() - t0;
    js::Value receipt = js::Value::object();
    receipt.set("status", js::Value::str("VERIFIED"));
    receipt.set("verifier_version", js::Value::str(VERIFIER_VERSION));
    receipt.set("verifier_sha256", js::Value::str(verifier_sha256));
    receipt.set("certificate_path", js::Value::str(cert.path));
    receipt.set("certificate_sha256", js::Value::str(cert.sha256));
    receipt.set("certificate_type", js::Value::str(CERT_TYPE));
    receipt.set("dimension", js::Value::integer(7));
    receipt.set("R_sq", js::Value::str(cert.R_sq.str()));
    js::Value sh = js::Value::array();
    for (const auto& s : cert.shells) sh.push(js::Value::str(s.str()));
    receipt.set("shells", sh);
    receipt.set("d_end_basis", js::Value::str(cert.d_end_basis.str()));
    js::Value dg = js::Value::array();
    for (long d : cert.degs) dg.push(js::Value::integer(d));
    receipt.set("degs", dg);
    receipt.set("D", js::Value::integer(cert.D));
    js::Value rv = js::Value::array();
    for (long r : cert.rs) rv.push(js::Value::integer(r));
    receipt.set("rs", rv);
    receipt.set("exact_U7_bound", js::Value::str((cert.t / Q(2L)).str()));
    receipt.set("exact_U7_float", js::Value::real((cert.t / Q(2L)).to_double()));
    receipt.set("claimed_density_bound", js::Value::str(cert.claimed_dens.str()));
    receipt.set("claimed_density_float", js::Value::real(cert.claimed_dens.to_double()));
    receipt.set("arb_cell_volume_lb", js::Value::str(cell_vol_lb.str()));
    receipt.set("arb_density_enclosure", js::Value::str(dens_arb.str()));
    receipt.set("arb_density_upper_f64", js::Value::real(arb_upper_f64(dens_arb)));
    receipt.set("partition", part);
    receipt.set("components", js::Value::integer((long long)comps.size()));
    receipt.set("components_reused_from_checkpoint", js::Value::integer((long long)(comps.size() - todo.size())));
    js::Value checks = js::Value::object();
    js::Value psd = js::Value::object();
    psd.set("passed", js::Value::boolean(true));
    psd.set("seconds", js::Value::real(psd_time));
    checks.set("ldlt_psd", psd);
    js::Value cd = res_D;
    cd.set("seconds", js::Value::real(d_time));
    checks.set("condition_D", cd);
    js::Value cp = js::Value::object();
    cp.set("passed", js::Value::boolean(true));
    cp.set("total_boxes", js::Value::integer(p_boxes));
    checks.set("condition_P", cp);
    js::Value ct = js::Value::object();
    ct.set("passed", js::Value::boolean(true));
    ct.set("total_boxes", js::Value::integer(t_boxes));
    js::Value bys = js::Value::array();
    for (long b : t_by_shell) bys.push(js::Value::integer(b));
    ct.set("boxes_by_shell", bys);
    checks.set("condition_T", ct);
    checks.set("P_and_T_seconds", js::Value::real(pt_time));
    receipt.set("checks", checks);
    receipt.set("total_seconds", js::Value::real(total_time));
    if (opt.verbose)
        std::printf("[5/5] VERIFIED! %ld-bit Arb density = %s < %s = %s (total %.1fs)\n", (long)py::ctx.prec, dens_arb.str().c_str(),
                    cert.claimed_dens.str().c_str(), py::format_f(cert.claimed_dens.to_double(), 12).c_str(), total_time),
            std::fflush(stdout);
    return receipt;
}

}  // namespace d7
