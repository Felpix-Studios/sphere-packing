// C++ port of verify/D5/quadratic_triple.py (v3.5.2) and verify/D6/quadratic_triple.py (v3.2,
// a byte prefix of the D5 file). Only the code that the installed bound reaches is ported:
//   bound()                          final install_into_namespace (v3)
//   arb_simplex_bound_final          D5: v3.5.1 definition (v3.2 chain, then the adaptive Taylor bound)
//   arb_simplex_bound_v3             D6, and the v3.2 chain for D5 (moment bound, then v2 safe)
//   arb_simplex_bound_v2_safe        v2 subdivision bound with ArithmeticError -> +inf
//   v1_arb_simplex_bound             v1 bound
// The numeric search routines (numeric_simplex, improve_envelope, *_float) and the superseded
// v3.3/v3.4 bounds are never called by a checker and are not ported.
// V supplies the dimension's own arb_box, arb_upper_f64 and arb_lower_f64, as the Python
// SimpleNamespace snapshot of the checker module does.
#pragma once
#include <flint/fmpz.h>

#include <array>
#include <cmath>
#include <limits>
#include <map>
#include <optional>
#include <utility>
#include <vector>

#include "arbx.hpp"
#include "pyerr.hpp"
#include "rational.hpp"

namespace quad {

using py::Arb;
constexpr double INF = std::numeric_limits<double>::infinity();

inline double pymin(double a, double b) { return b < a ? b : a; }  // Python min(a, b)
inline double pymax(double a, double b) { return b > a ? b : a; }  // Python max(a, b)

using Cell = std::array<std::array<double, 3>, 3>;

inline std::vector<Cell> simplex_cells(int depth) {
    std::vector<Cell> result = {Cell{{{1., 0., 0.}, {0., 1., 0.}, {0., 0., 1.}}}};
    for (int it = 0; it < depth; it++) {
        std::vector<Cell> children;
        for (const auto& t : result) {
            const auto &a = t[0], &b = t[1], &c = t[2];
            std::array<double, 3> ab, ac, bc;
            for (int i = 0; i < 3; i++) { ab[i] = (a[i] + b[i]) / 2; ac[i] = (a[i] + c[i]) / 2; bc[i] = (b[i] + c[i]) / 2; }
            children.push_back(Cell{a, ab, ac});
            children.push_back(Cell{ab, b, bc});
            children.push_back(Cell{ac, bc, c});
            children.push_back(Cell{ab, bc, ac});
        }
        result = children;
    }
    return result;
}

inline const std::vector<Cell>& CELLS() {
    static const std::vector<Cell> cells = simplex_cells(2);  // SUBDIVISION_DEPTH = 2
    return cells;
}

// _MOMENT_EXPONENTS and _MOMENT_WEIGHTS
inline const std::array<std::array<int, 3>, 6>& MOMENT_EXPONENTS() {
    static const std::array<std::array<int, 3>, 6> e = {{{2, 0, 0}, {0, 2, 0}, {0, 0, 2}, {1, 1, 0}, {1, 0, 1}, {0, 1, 1}}};
    return e;
}
inline long factorial_l(int n) { long r = 1; for (int i = 2; i <= n; i++) r *= i; return r; }
inline const std::array<std::array<py::Q, 6>, 6>& MOMENT_WEIGHTS() {
    static const std::array<std::array<py::Q, 6>, 6> w = [] {
        std::array<std::array<py::Q, 6>, 6> out;
        const auto& E = MOMENT_EXPONENTS();
        for (int i = 0; i < 6; i++)
            for (int j = 0; j < 6; j++) {
                long p = 1;
                for (int k = 0; k < 3; k++) p *= factorial_l(E[i][k] + E[j][k]);
                out[i][j] = py::Q(2 * p, factorial_l(6));
            }
        return out;
    }();
    return w;
}

// Insertion-ordered map from exponent triples to balls: Python dict iteration order sets the
// order of every Arb summation below.
struct OrderedPoly {
    std::vector<std::pair<std::array<int, 3>, Arb>> items;
    std::map<std::array<int, 3>, size_t> where;
    Arb get(const std::array<int, 3>& k) const { auto it = where.find(k); return it == where.end() ? Arb(0L) : items[it->second].second; }
    void put(const std::array<int, 3>& k, const Arb& v) {
        auto it = where.find(k);
        if (it == where.end()) { where[k] = items.size(); items.push_back({k, v}); }
        else items[it->second].second = v;
    }
};

inline Arb arb_fmpz(const fmpz_t z) { return Arb::from_fmpz(z); }

template <class V, int DIM>
struct Bound {
    static_assert(DIM == 5 || DIM == 6, "dimension");
    static constexpr int SHIFTED_EULER_TERMS = 64;

    // scalar_ratio (v1)
    static Arb scalar_ratio(const Arb& x) {
        py::require(x >= 0L);
        Arb z = Arb(2L) / (Arb(1L) + (Arb(1L) + x).sqrt());
        Arb k = Arb(1L) - z;
        if (DIM == 5) return py::pow(z, 3L) * (Arb(1L) + Arb(3L) * k / 5L);
        return py::pow(z, 3L) * (Arb(1L) + Arb(9L) * k / 11L + Arb(18L) * k * k / 143L);
    }
    static Arb scalar_ratio_v2(const Arb& x) {
        py::require(x >= 0L);
        Arb z = Arb(2L) / (Arb(1L) + (Arb(1L) + x).sqrt());
        Arb eta = Arb(1L) - z;
        if (DIM == 5) return py::pow(z, 3L) * (Arb(1L) + Arb(3L) * eta / 5L);
        return py::pow(z, 3L) * (Arb(1L) + Arb(9L) * eta / 11L + Arb(18L) * py::pow(eta, 2L) / 143L
                                 - Arb(2L) * py::pow(eta, 3L) / 143L + Arb(9L) * py::pow(eta, 4L) / 2431L);
    }
    static Arb curvature_upper(const Arb& x) {
        py::require(x >= 0L);
        Arb z = Arb(2L) / (Arb(1L) + (Arb(1L) + x).sqrt());
        if (DIM == 5) return 3L * py::pow(z, 6L) / (4L * (Arb(1L) + x).sqrt());
        return 90L * py::pow(z, 7L) / 143L;
    }

    using Six = std::array<double, 6>;
    using Co = std::array<Arb, 6>;

    // det = 1-a*a-b*b-c*c+2*a*b*c with Python ints
    static Arb det_of(const Arb& a, const Arb& b, const Arb& c) { return 1L - a * a - b * b - c * c + 2L * a * b * c; }
    static Co co_of(const Arb& a, const Arb& b, const Arb& c) {
        return Co{1L - c * c, 1L - b * b, 1L - a * a, b * c - a, a * c - b, a * b - c};
    }
    // The v1/v2/moment functions build det and co with arb(1), arb(2); the values are identical
    // to the int forms (an int converts to the same exact ball).

    static Arb tight_p2_corner(const std::array<double, 3>& d, const Six& bounds, const Arb& previous) {
        for (double v : bounds) if (!(std::isfinite(v) && -1 <= v && v <= 1)) return previous;
        for (int i = 0; i < 3; i++) if (!(bounds[2 * i] <= bounds[2 * i + 1])) return previous;
        std::array<Arb, 3> h = {Arb::from_double(d[0]) / 2L, Arb::from_double(d[1]) / 2L, Arb::from_double(d[2]) / 2L};
        std::vector<Arb> values;
        for (int side = 0; side < 2; side++) {
            Arb a = Arb::from_double(bounds[0 + side]), b = Arb::from_double(bounds[2 + side]), c = Arb::from_double(bounds[4 + side]);
            Arb det = det_of(a, b, c);
            if (!(det > 0L)) return previous;
            Co co = co_of(a, b, c);
            std::array<Arb, 3> lam = {(co[0] * h[0] + co[3] * h[1] + co[4] * h[2]) / det,
                                      (co[3] * h[0] + co[1] * h[1] + co[5] * h[2]) / det,
                                      (co[4] * h[0] + co[5] * h[1] + co[2] * h[2]) / det};
            for (const auto& x : lam) if (!(x > 0L)) return previous;
            Arb s(0L);
            for (int i = 0; i < 3; i++) s = s + h[i] * lam[i];
            values.push_back(s);
        }
        return values[0].union_(values[1]);
    }

    static std::array<Arb, 3> tight_lambda_corners(const std::array<double, 3>& d, const Six& bounds, const Co& co, const Arb& det,
                                                   const std::array<Arb, 3>& previous) {
        for (double v : bounds) if (!(std::isfinite(v) && -1 <= v && v <= 1)) return previous;
        for (int i = 0; i < 3; i++) if (!(bounds[2 * i] <= bounds[2 * i + 1])) return previous;
        if (!(det > 0L)) return previous;
        for (const auto& x : previous) if (!(x > 0L)) return previous;
        Arb inverse[3][3] = {{co[0] / det, co[3] / det, co[4] / det},
                             {co[3] / det, co[1] / det, co[5] / det},
                             {co[4] / det, co[5] / det, co[2] / det}};
        std::array<Arb, 3> h = {Arb::from_double(d[0]) / 2L, Arb::from_double(d[1]) / 2L, Arb::from_double(d[2]) / 2L};
        std::array<Arb, 3> result = previous;
        const int axes[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (int r = 0; r < 3; r++) {
            std::vector<int> signs;
            for (const auto& ij : axes) {
                int i = ij[0], j = ij[1];
                Arb derivative = -(inverse[r][i] * previous[j] + inverse[r][j] * previous[i]);
                if (derivative > 0L) signs.push_back(1);
                else if (derivative < 0L) signs.push_back(-1);
                else break;
            }
            if (signs.size() != 3) continue;
            std::vector<Arb> values;
            for (int side = 0; side < 2; side++) {
                Arb abc[3];
                for (int k = 0; k < 3; k++) abc[k] = Arb::from_double(bounds[2 * k + (signs[k] > 0 ? side : 1 - side)]);
                const Arb &a = abc[0], &b = abc[1], &c = abc[2];
                Arb corner_det = det_of(a, b, c);
                if (!(corner_det > 0L)) break;
                Co cc = co_of(a, b, c);
                const Arb* rows[3][3] = {{&cc[0], &cc[3], &cc[4]}, {&cc[3], &cc[1], &cc[5]}, {&cc[4], &cc[5], &cc[2]}};
                Arb s(0L);
                for (int k = 0; k < 3; k++) s = s + *rows[r][k] * h[k];
                Arb value = s / corner_det;
                if (!(value > 0L)) break;
                values.push_back(value);
            }
            if (values.size() == 2) {
                Arb candidate = values[0].union_(values[1]);
                if (candidate.rad() < previous[r].rad()) result[r] = candidate;
            }
        }
        return result;
    }

    struct Setup {  // the shared front of every bound below
        Arb det;
        Co co;
        std::array<Arb, 3> h, l;
        Arb p2;
    };

    static Arb raw_prefactor_v(const Arb& delta, const std::array<Arb, 3>& l, const Arb& det) {
        // (arb.pi()*delta**4/192 if dim==5 else 4*arb.pi()*delta**4*delta.sqrt()/945)/(l1*l2*l3*det.sqrt())
        Arb top = DIM == 5 ? Arb::pi() * py::pow(delta, 4L) / 192L : 4L * Arb::pi() * py::pow(delta, 4L) * delta.sqrt() / 945L;
        return top / (l[0] * l[1] * l[2] * det.sqrt());
    }

    static std::array<Arb, 6> q_of(const Co& co, const Arb& det, const std::array<Arb, 3>& l) {
        return {co[0] / (det * l[0] * l[0]), co[1] / (det * l[1] * l[1]), co[2] / (det * l[2] * l[2]),
                co[3] / (det * l[0] * l[1]), co[4] / (det * l[0] * l[2]), co[5] / (det * l[1] * l[2])};
    }

    static double v1_arb_simplex_bound(double d1, double d2, double d3, const Six& bd, const Arb& /*R*/, const Arb& R_sq) {
        Arb A = V::arb_box(bd[0], bd[1]), B = V::arb_box(bd[2], bd[3]), C = V::arb_box(bd[4], bd[5]);
        Arb det = Arb(1L) - A * A - B * B - C * C + Arb(2L) * A * B * C;
        if (!(det > 0L)) return INF;
        Co co = {Arb(1L) - C * C, Arb(1L) - B * B, Arb(1L) - A * A, B * C - A, A * C - B, A * B - C};
        Arb h1 = Arb::from_double(d1) / 2L, h2 = Arb::from_double(d2) / 2L, h3 = Arb::from_double(d3) / 2L;
        std::array<Arb, 3> l = {(co[0] * h1 + co[3] * h2 + co[4] * h3) / det, (co[3] * h1 + co[1] * h2 + co[5] * h3) / det,
                                (co[4] * h1 + co[5] * h2 + co[2] * h3) / det};
        if (!(l[0] > 0L && l[1] > 0L && l[2] > 0L)) return INF;
        std::array<double, 3> dd = {d1, d2, d3};
        l = tight_lambda_corners(dd, bd, co, det, l);
        Arb p2 = tight_p2_corner(dd, bd, h1 * l[0] + h2 * l[1] + h3 * l[2]);
        if (p2 >= R_sq) return 0.0;
        double delta_hi = V::arb_upper_f64(R_sq - p2);
        if (!std::isfinite(delta_hi) || delta_hi <= 0 || !(p2 > 0L)) return INF;
        Arb delta = Arb::from_double(delta_hi);
        auto q = q_of(co, det, l);
        double m_lo = V::arb_lower_f64(1L / p2);
        double M_hi = V::arb_upper_f64(q[0]);
        M_hi = pymax(M_hi, V::arb_upper_f64(q[1]));
        M_hi = pymax(M_hi, V::arb_upper_f64(q[2]));
        Arb qs(0L);
        for (const auto& x : q) qs = qs + x;
        double E_lo = pymax(m_lo, V::arb_lower_f64(qs / 6L));
        if (!(std::isfinite(m_lo) && std::isfinite(M_hi) && std::isfinite(E_lo))) return INF;
        if (!(0 < m_lo && m_lo < M_hi && E_lo <= M_hi)) return INF;
        Arb m = Arb::from_double(m_lo), M = Arb::from_double(M_hi), E = Arb::from_double(E_lo);
        Arb weight = (E - m) / (M - m);
        Arb ratio = (1L - weight) * scalar_ratio(m * delta) + weight * scalar_ratio(M * delta);
        Arb raw = raw_prefactor_v(delta, l, det);
        return pymax(0.0, V::arb_upper_f64(raw * ratio));
    }

    static std::array<std::array<Arb, 3>, 3> local_matrix(const std::array<std::array<Arb, 3>, 3>& matrix, const Cell& vtx) {
        std::array<std::array<Arb, 3>, 3> out;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                Arb s(0L);
                for (int k = 0; k < 3; k++)
                    for (int l = 0; l < 3; l++) s = s + (vtx[i][k] * matrix[k][l]) * vtx[j][l];
                out[i][j] = s;
            }
        return out;
    }

    static double v2_arb_simplex_bound(double d1, double d2, double d3, const Six& bd, const Arb& R, const Arb& R_sq,
                                       std::optional<double> target_ub) {
        double old = v1_arb_simplex_bound(d1, d2, d3, bd, R, R_sq);
        if (!std::isfinite(old) || old <= 0 || (target_ub && old <= *target_ub)) return old;
        Arb A = V::arb_box(bd[0], bd[1]), B = V::arb_box(bd[2], bd[3]), C = V::arb_box(bd[4], bd[5]);
        Arb det = Arb(1L) - A * A - B * B - C * C + Arb(2L) * A * B * C;
        if (!(det > 0L)) return old;
        Co co = {Arb(1L) - C * C, Arb(1L) - B * B, Arb(1L) - A * A, B * C - A, A * C - B, A * B - C};
        Arb h1 = Arb::from_double(d1) / 2L, h2 = Arb::from_double(d2) / 2L, h3 = Arb::from_double(d3) / 2L;
        std::array<Arb, 3> l = {(co[0] * h1 + co[3] * h2 + co[4] * h3) / det, (co[3] * h1 + co[1] * h2 + co[5] * h3) / det,
                                (co[4] * h1 + co[5] * h2 + co[2] * h3) / det};
        if (!(l[0] > 0L && l[1] > 0L && l[2] > 0L)) return old;
        std::array<double, 3> dd = {d1, d2, d3};
        l = tight_lambda_corners(dd, bd, co, det, l);
        Arb p2 = tight_p2_corner(dd, bd, h1 * l[0] + h2 * l[1] + h3 * l[2]);
        if (p2 >= R_sq) return 0.;
        double delta_hi = V::arb_upper_f64(R_sq - p2);
        double m_lo = V::arb_lower_f64(1L / p2);
        if (!(std::isfinite(delta_hi) && std::isfinite(m_lo) && delta_hi > 0 && m_lo > 0)) return old;
        Arb delta = Arb::from_double(delta_hi);
        auto q = q_of(co, det, l);
        std::array<std::array<Arb, 3>, 3> matrix = {{{q[0], q[3], q[4]}, {q[3], q[1], q[5]}, {q[4], q[5], q[2]}}};
        Arb ratio(0L);
        for (const auto& vertices : CELLS()) {
            auto Cm = local_matrix(matrix, vertices);
            std::array<Arb, 3> rows;
            for (int i = 0; i < 3; i++) { Arb s(0L); for (int j = 0; j < 3; j++) s = s + Cm[i][j]; rows[i] = s; }
            Arb all_entries(0L);
            for (int i = 0; i < 3; i++) all_entries = all_entries + rows[i];
            double tangent = 0;
            for (int i = 0; i < 3; i++) {
                double t = V::arb_lower_f64(2L * rows[i] / 3L - all_entries / 9L);
                tangent = i == 0 ? t : pymin(tangent, t);
            }
            double mn = 0;
            bool first = true;
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    double t = V::arb_lower_f64(Cm[i][j]);
                    mn = first ? t : pymin(mn, t);
                    first = false;
                }
            double lower = pymax(pymax(m_lo, mn), tangent);
            double upper = V::arb_upper_f64(Cm[0][0]);
            upper = pymax(upper, V::arb_upper_f64(Cm[1][1]));
            upper = pymax(upper, V::arb_upper_f64(Cm[2][2]));
            Arb diag(0L);
            for (int i = 0; i < 3; i++) diag = diag + Cm[i][i];
            double mean = pymax(lower, V::arb_lower_f64((diag + all_entries) / 12L));
            if (!(std::isfinite(lower) && std::isfinite(upper) && std::isfinite(mean)) || lower <= 0 || mean > upper) return old;
            if (upper <= lower) { ratio += scalar_ratio_v2(Arb::from_double(lower) * delta); continue; }
            Arb weight = (Arb::from_double(mean) - Arb::from_double(lower)) / (Arb::from_double(upper) - Arb::from_double(lower));
            ratio += (1L - weight) * scalar_ratio_v2(Arb::from_double(lower) * delta) + weight * scalar_ratio_v2(Arb::from_double(upper) * delta);
        }
        ratio = ratio / (long)CELLS().size();
        Arb raw = raw_prefactor_v(delta, l, det);
        return pymin(old, pymax(0., V::arb_upper_f64(raw * ratio)));
    }

    static double v2_safe(double d1, double d2, double d3, const Six& bd, const Arb& R, const Arb& R_sq, std::optional<double> t) {
        try {
            return v2_arb_simplex_bound(d1, d2, d3, bd, R, R_sq, t);
        } catch (const py::ArithmeticError&) {
            return INF;
        }
    }

    static std::pair<Arb, Arb> simplex_moments(const std::array<Arb, 6>& q) {
        std::array<Arb, 6> coefficients = {q[0], q[1], q[2], 2L * q[3], 2L * q[4], 2L * q[5]};
        Arb mean(0L);
        for (const auto& x : q) mean = mean + x;
        mean = mean / 6L;
        Arb second(0L);
        const auto& W = MOMENT_WEIGHTS();
        for (int i = 0; i < 6; i++)
            for (int j = i; j < 6; j++) {
                py::Q w = W[i][j] * py::Q(i == j ? 1L : 2L);
                second = second + coefficients[i] * coefficients[j] * arb_fmpz(fmpq_numref(w.v)) / arb_fmpz(fmpq_denref(w.v));
            }
        return {mean, second};
    }

    static double moment_arb_bound_raw(double d1, double d2, double d3, const Six& bd, const Arb& /*R*/, const Arb& R_sq) {
        Arb A = V::arb_box(bd[0], bd[1]), B = V::arb_box(bd[2], bd[3]), C = V::arb_box(bd[4], bd[5]);
        Arb det = Arb(1L) - A * A - B * B - C * C + Arb(2L) * A * B * C;
        if (!(det > 0L)) return INF;
        Co co = {Arb(1L) - C * C, Arb(1L) - B * B, Arb(1L) - A * A, B * C - A, A * C - B, A * B - C};
        Arb h1 = Arb::from_double(d1) / 2L, h2 = Arb::from_double(d2) / 2L, h3 = Arb::from_double(d3) / 2L;
        std::array<Arb, 3> l = {(co[0] * h1 + co[3] * h2 + co[4] * h3) / det, (co[3] * h1 + co[1] * h2 + co[5] * h3) / det,
                                (co[4] * h1 + co[5] * h2 + co[2] * h3) / det};
        if (!(l[0] > 0L && l[1] > 0L && l[2] > 0L)) return INF;
        std::array<double, 3> dd = {d1, d2, d3};
        l = tight_lambda_corners(dd, bd, co, det, l);
        Arb p2 = tight_p2_corner(dd, bd, h1 * l[0] + h2 * l[1] + h3 * l[2]);
        if (p2 >= R_sq) return 0.;
        double dhi = V::arb_upper_f64(R_sq - p2);
        double mlo = V::arb_lower_f64(1L / p2);
        if (!(std::isfinite(dhi) && std::isfinite(mlo) && dhi > 0 && mlo > 0)) return INF;
        auto q = q_of(co, det, l);
        auto [mean, second] = simplex_moments(q);
        double meanlo = pymax(mlo, V::arb_lower_f64(mean));
        double varhi = V::arb_upper_f64(second - mean * mean);
        if (!(std::isfinite(meanlo) && std::isfinite(varhi) && varhi >= 0)) return INF;
        Arb delta = Arb::from_double(dhi);
        Arb ratio = scalar_ratio_v2(delta * Arb::from_double(meanlo))
                    + py::pow(delta, 2L) * curvature_upper(delta * Arb::from_double(mlo)) * Arb::from_double(varhi) / 2L;
        Arb raw = raw_prefactor_v(delta, l, det);
        return pymax(0., V::arb_upper_f64(raw * ratio));
    }
    static double moment_arb_bound(double d1, double d2, double d3, const Six& bd, const Arb& R, const Arb& R_sq) {
        try {
            return moment_arb_bound_raw(d1, d2, d3, bd, R, R_sq);
        } catch (const py::ArithmeticError&) {
            return INF;
        }
    }

    // arb_simplex_bound as of v3 (line 326): the D6 final chain and the D5 _v3p2 chain.
    static double arb_simplex_bound_v3(double d1, double d2, double d3, const Six& bd, const Arb& R, const Arb& R_sq,
                                       std::optional<double> target_ub) {
        double improved = moment_arb_bound(d1, d2, d3, bd, R, R_sq);
        if (improved == 0. || (target_ub && improved <= *target_ub)) return improved;
        return pymin(improved, v2_safe(d1, d2, d3, bd, R, R_sq, target_ub));
    }

    // ---- v3.3 coefficients and v3.4 Euler coefficients (used by the adaptive bound)
    static std::vector<Arb> shifted_f5_coefficients(const Arb& a, int order) {
        py::require(0 <= order && order <= 12 && a >= 0L);
        Arb s = (1L + a).sqrt();
        std::vector<Arb> z = {Arb(2L) / (1L + s)};
        for (int n = 1; n <= order; n++) {
            Arb first(0L), second(0L);
            for (int i = 1; i < n; i++) first = first + z[i] * z[n - i];
            for (int i = 0; i < n; i++) second = second + z[i] * z[n - 1 - i];
            z.push_back(-(a * first + second) / (4L * s));
        }
        std::vector<Arb> power(order + 1, Arb(0L));
        power[0] = Arb(1L);
        for (int it = 0; it < 5; it++) {
            std::vector<Arb> next;
            for (int n = 0; n <= order; n++) {
                Arb s2(0L);
                for (int i = 0; i <= n; i++) s2 = s2 + power[i] * z[n - i];
                next.push_back(s2);
            }
            power = next;
        }
        std::vector<Arb> out = {(8L * py::pow(z[0], 3L) - 3L * py::pow(z[0], 4L)) / 5L};
        for (int n = 1; n <= order; n++) out.push_back(-3L * power[n - 1] / (long)(5 * n));
        return out;
    }

    static std::vector<Arb> euler_ratio_coefficients(int dim, const Arb& a, int order, int even_terms) {
        py::require((dim == 5 || dim == 6) && a >= 0L);
        py::require(0 <= order && order <= 12);
        py::require(even_terms >= 0 && even_terms % 2 == 0);
        std::vector<Arb> coefficients;
        py::Q initial(1L);
        for (int j = 0; j <= order; j++) {
            if (j) {
                long k = j - 1;
                initial = initial * py::Q((2 * k + 3) * (k + 2), (k + 1) * (2 * k + dim + 5));
            }
            Arb term = Arb::from_fmpz(fmpq_numref(initial.v)) / Arb::from_fmpz(fmpq_denref(initial.v));
            Arb partial = term;
            std::optional<Arb> even;
            if (even_terms == 0) even = partial;
            for (int l = 0; l <= even_terms; l++) {
                term = term * ((-a) * (long)((2 * j + 3 + 2 * l) * (j + 2 + l)) / (long)((l + 1) * (2 * j + dim + 5 + 2 * l)));
                partial = partial + term;
                if (l + 1 == even_terms) even = partial;
            }
            py::require(even.has_value());
            long sign = (j % 2 == 0) ? 1 : -1;  // (-1)**j
            coefficients.push_back((sign * *even).union_(sign * partial));
        }
        return coefficients;
    }

    static double adaptive_shifted_integral_upper(const std::array<Arb, 6>& q, const Arb& m, const Arb& delta, const Arb& raw,
                                                  std::optional<double> target_ub, int order = 12) {
        py::require(0 <= order && order <= 12 && order % 2 == 0);
        py::require(m >= 0L && delta >= 0L && raw > 0L);
        Arb a = delta * m;
        if (DIM == 6 && !(a <= Arb(1L) / 2L)) return INF;
        std::vector<Arb> coeff = DIM == 5 ? shifted_f5_coefficients(a, order) : euler_ratio_coefficients(6, a, order, SHIFTED_EULER_TERMS);
        std::optional<Arb> target;
        if (target_ub && std::isfinite(*target_ub)) target = Arb::from_double(*target_ub);
        OrderedPoly polynomial;
        polynomial.put({0, 0, 0}, Arb(1L));
        std::array<Arb, 6> qshift = {q[0] - m, q[1] - m, q[2] - m, 2L * (q[3] - m), 2L * (q[4] - m), 2L * (q[5] - m)};
        Arb partial = coeff[0];
        double best = INF;
        double upper = V::arb_upper_f64(raw * partial);
        if (std::isfinite(upper) && upper >= 0) best = upper;
        if (target && Arb::from_double(best) <= *target) return best;
        const auto& E = MOMENT_EXPONENTS();
        fmpz_t num, den, f;
        fmpz_init(num); fmpz_init(den); fmpz_init(f);
        for (int k = 1; k <= order; k++) {
            OrderedPoly product;
            for (const auto& [exponent, value] : polynomial.items) {
                for (int s = 0; s < 6; s++) {
                    std::array<int, 3> key = {exponent[0] + E[s][0], exponent[1] + E[s][1], exponent[2] + E[s][2]};
                    product.put(key, product.get(key) + value * qshift[s]);
                }
            }
            polynomial = std::move(product);
            fmpz_fac_ui(den, (ulong)(2 * k + 2));
            Arb moment(0L);
            for (const auto& [exponent, value] : polynomial.items) {
                fmpz_set_ui(num, 2);
                for (int j = 0; j < 3; j++) { fmpz_fac_ui(f, (ulong)exponent[j]); fmpz_mul(num, num, f); }
                moment = moment + value * Arb::from_fmpz(num) / Arb::from_fmpz(den);
            }
            partial = partial + coeff[k] * py::pow(delta, (long)k) * moment;
            Arb value = raw * partial;
            if (k % 2 == 0) {
                upper = V::arb_upper_f64(value);
                if (std::isfinite(upper) && upper >= 0) best = pymin(best, upper);
                if (target && Arb::from_double(best) <= *target) { fmpz_clear(num); fmpz_clear(den); fmpz_clear(f); return best; }
            } else if (target && value > *target) {
                fmpz_clear(num); fmpz_clear(den); fmpz_clear(f);
                return best;
            }
        }
        fmpz_clear(num); fmpz_clear(den); fmpz_clear(f);
        return best;
    }

    static double adaptive_shifted_arb_bound_raw(double d1, double d2, double d3, const Six& bd, const Arb& /*R*/, const Arb& R_sq,
                                                 std::optional<double> target_ub) {
        Arb A = V::arb_box(bd[0], bd[1]), B = V::arb_box(bd[2], bd[3]), C = V::arb_box(bd[4], bd[5]);
        Arb det = det_of(A, B, C);
        Co co = co_of(A, B, C);
        if (!(det > 0L) || !(co[0] > 0L && co[1] > 0L && co[2] > 0L)) return INF;
        Arb h1 = Arb::from_double(d1) / 2L, h2 = Arb::from_double(d2) / 2L, h3 = Arb::from_double(d3) / 2L;
        std::array<Arb, 3> l = {(co[0] * h1 + co[3] * h2 + co[4] * h3) / det, (co[3] * h1 + co[1] * h2 + co[5] * h3) / det,
                                (co[4] * h1 + co[5] * h2 + co[2] * h3) / det};
        if (!(l[0] > 0L && l[1] > 0L && l[2] > 0L)) return INF;
        std::array<double, 3> dd = {d1, d2, d3};
        l = tight_lambda_corners(dd, bd, co, det, l);
        Arb p2 = tight_p2_corner(dd, bd, h1 * l[0] + h2 * l[1] + h3 * l[2]);
        if (p2 >= R_sq) return 0.;
        if (!(p2 > 0L)) return INF;
        double dhi = V::arb_upper_f64(R_sq - p2);
        double mlo = V::arb_lower_f64(1L / p2);
        if (!(std::isfinite(dhi) && std::isfinite(mlo) && dhi > 0 && mlo > 0)) return INF;
        Arb delta = Arb::from_double(dhi), m = Arb::from_double(mlo);
        if (DIM == 6 && !(delta * m <= Arb(1L) / 2L)) return INF;
        auto q = q_of(co, det, l);
        Arb raw = DIM == 5 ? Arb::pi() * py::pow(delta, 4L) / (192L * l[0] * l[1] * l[2] * det.sqrt())
                           : 4L * Arb::pi() * py::pow(delta, 4L) * delta.sqrt() / (945L * l[0] * l[1] * l[2] * det.sqrt());
        if (!(raw > 0L)) return INF;
        return adaptive_shifted_integral_upper(q, m, delta, raw, target_ub);
    }
    static double adaptive_shifted_arb_bound(double d1, double d2, double d3, const Six& bd, const Arb& R, const Arb& R_sq,
                                             std::optional<double> t) {
        try {
            return adaptive_shifted_arb_bound_raw(d1, d2, d3, bd, R, R_sq, t);
        } catch (const py::ArithmeticError&) {
            return INF;
        }
    }

    // D5 final arb_simplex_bound (v3.5.1 definition).
    static double arb_simplex_bound_final(double d1, double d2, double d3, const Six& bd, const Arb& R, const Arb& R_sq,
                                          std::optional<double> target_ub) {
        double base = arb_simplex_bound_v3(d1, d2, d3, bd, R, R_sq, target_ub);
        if (base == 0. || (target_ub && base <= *target_ub)) return base;
        return pymin(base, adaptive_shifted_arb_bound(d1, d2, d3, bd, R, R_sq, target_ub));
    }
};

}  // namespace quad
