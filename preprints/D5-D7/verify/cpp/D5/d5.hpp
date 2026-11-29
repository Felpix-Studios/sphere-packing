// C++ port of verify/D5/verify_d5_bonferroni.py with the code installed at its import:
// quadratic_triple.py v3.5.2 (the final install_into_namespace) and the polynomial lemma
// guard. Function names and order follow the Python module so the two read side by side.
// The replay's component T, P depth extension and memoized pair cap are options here
// instead of AST edits and monkey patches; see the notes at each option.
#pragma once
#include <array>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <vector>

#include "../common/arbx.hpp"
#include "../common/json.hpp"
#include "../common/rational.hpp"
#include "../common/tensor.hpp"

namespace d5 {

using py::Arb;
using py::Q;
using py::T3;
using py::Poly;
using py::Matrix;
using py::Block;
using py::QT3;

extern const char* VERIFIER_VERSION;

// ---- parsing and exact utilities
Q parse_rat(const js::Value& val, const std::string& name);
long parse_pos_int(const js::Value& val, const std::string& name, bool allow_zero = false);
Matrix parse_sym_matrix(const js::Value& raw, long n, const std::string& name);
void exact_ldlt_psd(const Matrix& mat, const std::string& name);
Arb frac_to_arb(const Q& f);
double arb_upper_f64(const Arb& x);
double arb_lower_f64(const Arb& x);
double directed_float(const Q& value, bool upper);
std::pair<double, Q> clip_length(const Q& lo, const Q& hi, const Q& cut, bool right);
double outward_upper_sum(std::initializer_list<double> values);
double outward_lower_sum(std::initializer_list<double> values);
double outward_upper_difference(double left, double right);
double outward_lower_difference(double left, double right);

// ---- run-time binary64 environment
bool runtime_rounding_ok();
void require_runtime_rounding();
void check_runtime_binary64_arrays();
void require_finite_tensor(const T3& B, double err);
double coefficient_upper(const T3& B, double err);
double coefficient_lower(double value, double err);
Arb arb_box(double lo, double hi);

// ---- exact polynomials
Poly poly_add(const Poly& a, const Poly& b);
Poly poly_mul(const Poly& a, const Poly& b);
Poly poly_scale(const Poly& a, const Q& c);
Poly poly_compose_affine(const Poly& p, const Q& alpha, const Q& beta);
std::vector<Poly> legendre_polys_rat(long max_deg);
std::vector<Poly> gegenbauer_5d_rat(long D);
QT3 build_RB_monomial_3d(const Block& blk, long deg);
std::pair<Poly, Q> build_HB_poly_rat(const Block& blk, long deg);

// ---- Bernstein conversion and outward de Casteljau
std::vector<std::vector<Arb>> power_to_bernstein_matrix_arb(long deg, const Arb& lo, const Arb& hi);
std::pair<T3, double> tensor3_monomial_to_bernstein_f64_with_err(const QT3& C, const Arb& lo0, const Arb& hi0,
                                                                  const Arb& lo1, const Arb& hi1,
                                                                  const Arb& lo2, const Arb& hi2);
struct Split { T3 left, right; double err; };
Split split_bernstein_axis_f64(const T3& B, double err, int axis);
std::pair<T3, double> clip_bernstein_right_f64(const T3& B, double err, int axis, double t);
std::pair<T3, double> clip_bernstein_left_by_len_f64(const T3& B, double err, int axis, double len_clip);

// ---- D5 geometry in Arb
Arb V5_arb(const Arb& R);
std::vector<Arb> S5_poly_coeffs_arb(const Arb& R);
Arb Pi5_2_arb_point(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R);
std::optional<std::array<Arb, 3>> Pi5_2_grad_arb_box(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R);
double Pi5_2_lower_corner_f64(double d1_hi, double d2_hi, double u_lo, const Arb& R);
double Pi5_2_upper_corner_f64_original(double d1_lo, double d2_lo, double u_hi, const Arb& R);
// The name the T traversal calls. The D5 replay replaces it, per component, by an exact LRU
// memo of the original (run_T_components_cached_d5_portable.py); see set_pair_cap_memo.
double Pi5_2_upper_corner_f64(double d1_lo, double d2_lo, double u_hi, const Arb& R);

// Exposed for the certificate controls (test_d5_bonferroni.py calls them directly).
Arb G5_arb(const Arb& h, const Arb& x, const Arb& R);
double mvt_upper(const T3& tensor, double error, const std::array<std::pair<Q, Q>, 3>& bounds, const std::array<Arb, 3>& gradient,
                 const Arb& center_value);

// ---- conditions
js::Value verify_condition_D(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs,
                             const std::vector<Matrix>& As, const std::vector<Q>& z, const std::vector<Q>& c_Bs);
struct Witness { Q d1, d2, u; };
std::vector<Witness> coverage_witnesses();
// pair_max_depth: 60 in the checker; replay/extend_pair_depth.py raises only this failure cap.
js::Value verify_condition_P(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs, long D,
                             const std::vector<Matrix>& As, const std::vector<Poly>& H_Bs,
                             const std::vector<Witness>& witnesses, int pair_max_depth = 60);

double pi5_3_ub_arb_on_u_box_canonical(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi,
                                       double c_lo, double c_hi, const Arb& R, const Arb& R_sq, std::optional<double> target_ub);
// The bound after quadratic_triple.install_into_namespace(globals(), 5).
double pi5_3_ub_arb_on_u_box(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi,
                             double c_lo, double c_hi, const Arb& R, const Arb& R_sq, std::optional<double> target_ub);
bool check_radial_pocket_on_u_box(double poly_ub, double d_lo, double d_hi, double a_lo, double a_hi, double b_lo, double b_hi,
                                  double c_lo, double c_hi, const Arb& R, const Arb& R_sq, long max_rad_nodes = 120);

// A component of the exact dyadic partition (canonical_T_components.py): one outer shell and
// a path of (axis, side) splits from that shell's root box.
struct Component {
    long shell_index = 0;
    std::vector<std::pair<long, long>> path;
};

// How verify_condition_T obtains the polynomial lemma. kReal calls prove(); the two stubs are
// the guard controls' monkey patches (test_guard.py: module stub and function stub return
// {'status': 'LEMMA_DISABLED'}); kOptimized runs prove() as Python -O would, which the guard
// rejects before using the cap.
enum class LemmaMode { kReal, kStubModule, kStubFunction, kOptimized };

struct TOptions {
    const Component* component = nullptr;  // verify_condition_T_component when set
    long skip_shell = -1;                  // t_domain_controls.py source rewrite: skip this shell
    LemmaMode lemma = LemmaMode::kReal;
};
js::Value verify_condition_T(const Arb& R, const Arb& R_sq, const std::vector<Q>& shells, const std::vector<long>& degs,
                             const std::vector<Block>& Bs, const TOptions& options = TOptions());
std::array<Q, 6> restrict_bounds(const std::array<Q, 6>& root, const std::vector<std::pair<long, long>>& path);

// ---- polynomial lemma (polynomial_nonpositivity.py) and its guard
js::Value prove_polynomial_lemma(long dim, const Arb& R, const Arb& R_sq, const std::vector<Q>& shells,
                                 const std::vector<long>& degs, const std::vector<Block>& Bs);
std::string exact_polynomial_digest(long dim, const std::vector<Q>& shells, const std::vector<long>& degs,
                                    const std::vector<Block>& Bs);
// Returns the validated record; throws ValueError("Condition (T_polynomial) FAILED: lemma guard: ...").
js::Value require_polynomial_lemma(const js::Value& lemma, long dim, const std::vector<Q>& shells,
                                   const std::vector<long>& degs, const std::vector<Block>& Bs, bool optimized = false);
extern const char* GUARD_HELPER_SHA256;   // SHA-256 of the C++ lemma source, embedded at build time
extern const char* GUARD_CORE_SHA256;     // pinned SHA-256 of verify/D5/polynomial_core.cpp

// ---- exact pair-cap memo (run_T_components_cached_d5_portable.py ExactMemoizer)
struct MemoStats { long calls = 0, hits = 0, misses = 0, bypasses = 0, evictions = 0, maximum_entries = 65536, final_entries = 0, precision = 0; };
void set_pair_cap_memo(bool enabled, const Arb* radius, long limit = 65536);
MemoStats pair_cap_memo_stats();

// ---- whole certificate
struct Hooks {
    int pair_max_depth = 60;
    // verify_stages_transfer.py replaces verify_condition_T; when set, it is called instead.
    std::function<js::Value(const Arb&, const Arb&, const std::vector<Q>&, const std::vector<long>&, const std::vector<Block>&)> condition_T;
    std::function<void(const std::string&, const js::Value&)> captured;  // D and P results
};
js::Value verify_certificate(const std::string& cert_path, const std::string* receipt_path, bool verbose, const Hooks& hooks = Hooks());
js::Value triple_geometry_extension();
std::string quadratic_module_sha256();

// Parsed certificate inputs used by the replay tools.
struct Inputs {
    js::Value data;
    Q rho;
    std::vector<Q> shells;
    std::vector<long> degs;
    std::vector<Block> Bs;
};

void init_module();  // ctx.dps = 65 and the import-time environment check

}  // namespace d5
