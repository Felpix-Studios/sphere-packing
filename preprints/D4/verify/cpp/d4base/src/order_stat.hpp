// Mirrors verify/order_stat/verify_order_stat.py: the fail-closed exact rational + Arb checker for
// two-point radial kernel certificates, and the functions that verify_typed.py and assemble.py
// import from it.
#pragma once
#include <array>
#include <optional>
#include <string>
#include <vector>

#include "arbx.hpp"
#include "json.hpp"
#include "rational.hpp"
#include "tensor.hpp"

namespace d4::os {

using py::Arb;
using py::Q;
using Poly = std::vector<Q>;
using Matrix = std::vector<std::vector<Q>>;

// Module constants (computed at 200 bits, as the Python does at import).
const Arb& PI_ARB();
const Arb& R_ARB();

// Fr(idx, 1 << lvl) for idx up to 2^120 (the checkers' depth limits keep lvl far below that)
Q dyadic(unsigned __int128 idx, int lvl);

Arb arb_from_fr(const Q& x);
Q arb_upper_fr(const Arb& x);            // fails (FAIL: ... SystemExit) on non-finite balls
double arb_lower_float(const Arb& x);    // float64 <= every point of the ball, -inf if not finite

// exact rational LDL^T PSD check; pivots are returned either way, as the Python tuple does
std::pair<bool, std::vector<Q>> ldl_psd_exact(const Matrix& M);

Poly poly_mul(const Poly& p, const Poly& q);
Poly poly_add(const Poly& p, const Poly& q, const Q& cp = Q(1), const Q& cq = Q(1));
std::vector<Poly> cheb_T_series(const Q& alpha, const Q& beta, int n);
std::vector<Poly> gegen_G_series(const Q& alpha, const Q& beta, int D);
std::vector<Q> power_to_bernstein(const Poly& p, int deg);
std::vector<Q> poly_reparam_bernstein(const Poly& p, const Q& a, const Q& b);

Arb S_arb(const Q& d);
Arb Pi_arb(const Q& d1, const Q& d2, const Q& u);
double Pi_float_fast(double d1, double d2, double u);
std::optional<std::array<Arb, 4>> Pi_grad_bounds_arb(const Q& d0, const Q& d1, const Q& e0, const Q& e1, const Q& u0,
                                                     const Q& u1);
std::array<double, 3> Pi_grad_float_fast(double d1, double d2, double u);

// De Casteljau left sub-polynomial on [0, lam_up] along axis 2 (u).
py::T3 clip_bernstein_u_right(const py::T3& B, double lam_up);
Q amax_fr(const Q& d1, const Q& d2);

std::pair<py::T3, py::T3> split_bernstein_3d(const py::T3& B, int axis);

struct PairInfo {
    long closed = 0, grad_closed = 0, dropped = 0, arb_calls = 0;
    double worst_margin = 0.0;
    double seconds = 0.0;
};

// verify_cc27.verify runs the checker with its source rewritten: panels of the radial range per variable and a residual floor
struct PairPanels {
    Q first_lo, first_hi, second_lo, second_hi, floor_value;
};
PairInfo verify_pair_inequality(const std::vector<Matrix>& A, int D, int r, const Q& dmax, const Q& theta,
                                long max_boxes = 2000000, int max_depth = 75, const PairPanels* panels = nullptr);

Poly build_diag_poly_in_d(const std::vector<Matrix>& A, const std::vector<Q>& z, int D, int r, const Q& dmax);

struct Interval1D {
    long intervals = 0;
    double least_room = 0.0;
};
Interval1D verify_1d_bound(const Poly& g_poly, const Q& alpha_S, const Q& lo, const Q& hi, const Q& bound,
                           long max_intervals = 100000, int max_depth = 45);

// Runs the whole certificate check. Prints exactly what the Python prints; returns the receipt.
// Throws d4::SystemExit on failure after printing "FAIL: ...".
js::Value verify_certificate(const std::string& cert_path, const std::string* out_path);

int main_verify_order_stat(int argc, char** argv);

}  // namespace d4::os
