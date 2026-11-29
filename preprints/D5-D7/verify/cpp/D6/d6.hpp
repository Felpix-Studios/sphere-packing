// C++ port of verify/D6/verify_d6_bonferroni.py with the code installed at its import:
// quadratic_triple.py v3.2 (install_into_namespace(globals(), 6)) and the polynomial lemma
// guard. Function names and order follow the Python module so the two read side by side.
// Functions that are AST-identical in the D5 and D6 Python files (parse_rat, parse_pos_int,
// parse_sym_matrix, exact_ldlt_psd, frac_to_arb, poly_add, poly_mul, poly_scale,
// poly_compose_affine, legendre_polys_rat, build_HB_poly_rat, power_to_bernstein_matrix_arb,
// runtime_rounding_ok, require_runtime_rounding, check_runtime_binary64_arrays) are the D5
// implementations. Everything else is D6's own, because D6 uses different float helpers
// (nextafter by eight steps, NumPy-checked scales) and a different geometry.
#pragma once
#include <array>
#include <functional>
#include <optional>
#include <string>
#include <vector>

#include "../D5/d5.hpp"
#include "../common/arbx.hpp"
#include "../common/json.hpp"
#include "../common/polylemma.hpp"
#include "../common/tensor.hpp"

namespace d6 {

using py::Arb;
using py::Block;
using py::Matrix;
using py::Poly;
using py::Q;
using py::QT3;
using py::T3;

using d5::build_HB_poly_rat;
using d5::check_runtime_binary64_arrays;
using d5::exact_ldlt_psd;
using d5::frac_to_arb;
using d5::legendre_polys_rat;
using d5::parse_rat;
using d5::parse_sym_matrix;
using d5::poly_add;
using d5::poly_compose_affine;
using d5::poly_mul;
using d5::poly_scale;
using d5::power_to_bernstein_matrix_arb;
using d5::require_runtime_rounding;
using d5::runtime_rounding_ok;

extern const char* VERIFIER_VERSION;  // "d6-certification-v4"
constexpr int MAX_BERNSTEIN_DEGREE = 24;
constexpr double MAX_COEFFICIENT_SCALE = 1099511627776.0;  // 2.0 ** 40
constexpr double MIN_ROUNDOFF_SCALE = 0x1p-900;
constexpr double EPSILON = 0x1p-52;

// Python int semantics beyond 64 bits: a positive value this large is clamped to LONG_MAX/4 (every consumer
// compares it with a small bound or a length and rejects it), a negative one is rejected here with its text.
long parse_pos_int(const js::Value& val, const std::string& name, bool allow_zero = false);

// ---- float helpers
double arb_upper_f64(const Arb& x);
double arb_lower_f64(const Arb& x);
double fraction_upper_f64(const Q& value);
double fraction_lower_f64(const Q& value);
double outward_sum(std::initializer_list<double> values);
double outward_sum(const std::vector<double>& values);
double outward_max_plus_error(const T3& values, double err);
double bounded_scale(std::initializer_list<double> values);
double bounded_scale(const std::vector<double>& values);
double coefficient_scale(const T3& values, double error);
void check_binary64_environment();
Arb arb_box(double lo, double hi);

// np.linspace(-0.5, 0.5, n) for n >= 2, np.array([0.0]) for n = 1 (the MVT ramps of condition P).
std::vector<double> linspace_ramp(long n);

// ---- exact polynomials
std::vector<Poly> gegenbauer_6d_rat(long D);
QT3 build_RB_monomial_3d(const Block& blk, long deg);

// ---- Bernstein conversion and outward de Casteljau
std::pair<T3, double> tensor3_monomial_to_bernstein_f64_with_err(const QT3& C, const Arb& lo0, const Arb& hi0, const Arb& lo1, const Arb& hi1,
                                                                  const Arb& lo2, const Arb& hi2);
struct Split { T3 left, right; double err; };
Split split_bernstein_axis_f64(const T3& B, double err, int axis);
std::pair<T3, double> clip_bernstein_right_f64(const T3& B, double err, int axis, double t);
std::pair<T3, double> clip_bernstein_left_by_len_f64(const T3& B, double err, int axis, double len_clip);

// ---- D6 geometry in Arb
Arb V6_arb(const Arb& R);
Arb S6_arb_point(const Arb& d, const Arb& R);
Arb G6_arb(const Arb& h, const Arb& x, const Arb& R);
Arb H6_arb(const Arb& h, const Arb& x, const Arb& R);
Arb Pi6_2_arb_point(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R);
std::optional<std::array<Arb, 3>> Pi6_2_grad_arb_box(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R);
double Pi6_2_lower_corner_f64(double d1_hi, double d2_hi, double u_lo, const Arb& R);
double Pi6_2_upper_corner_f64(double d1_lo, double d2_lo, double u_hi, const Arb& R);

// ---- conditions
js::Value verify_condition_D(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs,
                             const std::vector<Matrix>& As, const std::vector<Q>& z, const std::vector<Q>& c_Bs);
// pair_max_depth: 60 in the checker; replay/extend_pair_depth.py raises only this failure cap.
js::Value verify_condition_P(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs, long D,
                             const std::vector<Matrix>& As, const std::vector<Poly>& H_Bs, int pair_max_depth = 60);
// The original (pre-install) bound.
double pi6_3_ub_arb_on_u_box_original(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo,
                                      double c_hi, const Arb& R, const Arb& R_sq, std::optional<double> target_ub);
// The bound after quadratic_triple.install_into_namespace(globals(), 6).
double pi6_3_ub_arb_on_u_box(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo, double c_hi,
                             const Arb& R, const Arb& R_sq, std::optional<double> target_ub);
bool check_radial_pocket_on_u_box(double poly_ub, double d_lo, double d_hi, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo,
                                  double c_hi, const Arb& R, const Arb& R_sq, long max_rad_nodes = 120);

// A component of an exact dyadic partition of T (canonical_T_components_d6.py): one outer shell and a
// path of (axis, side) splits from that shell's root box. root and box are the recorded bounds
// (lower and upper end of u12, u13, u23); restrict_heap asserts that the root equals the shell's root
// box and that the path ends at the recorded box. Only the guard controls use components in D6.
struct Component {
    long shell_index = 0;
    std::vector<std::pair<long, long>> path;
    std::array<Q, 6> root, box;
};

// How verify_condition_T obtains the polynomial lemma and which shells it runs. skip_shell is
// the t_domain_controls.py source rewrite; lemma mirrors the guard controls' stubs and -O probe;
// component is verify_condition_T_component (one shell, root heap restricted along the path).
struct TOptions {
    const Component* component = nullptr;
    long skip_shell = -1;
    d5::LemmaMode lemma = d5::LemmaMode::kReal;
};
js::Value verify_condition_T(const Arb& R, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs,
                             const std::vector<Block>& Bs, const TOptions& options = TOptions());

// ---- polynomial lemma (shared helper) with D6's own checker functions
js::Value prove_polynomial_lemma(const Arb& R, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs,
                                 const std::vector<Block>& Bs);
polylemma::Namespace lemma_namespace();

// ---- whole certificate
struct Hooks {
    int pair_max_depth = 60;
    // verify_stages_transfer.py replaces verify_condition_T; when set, it is called instead.
    std::function<js::Value(const Arb&, const Arb&, const std::vector<Q>&, const std::vector<long>&, const std::vector<Block>&)> condition_T;
    std::function<void(const std::string&, const js::Value&)> captured;  // D and P results
};
void density_check(const Arb& radius, const Q& cap, const Q& claim, Arb* cell, Arb* density);
js::Value verify_certificate(const std::string& cert_path, const std::string* receipt_path, bool verbose, const Hooks& hooks = Hooks());
js::Value triple_geometry_extension();
std::string quadratic_module_sha256();

void init_module();  // ctx.dps = 65 and the import-time environment check

}  // namespace d6
