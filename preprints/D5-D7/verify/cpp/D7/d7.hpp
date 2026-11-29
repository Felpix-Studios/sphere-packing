// C++ port of verify/D7/verify_d7_bonferroni.py. Function names and order follow the Python
// module so the two read side by side. The 36 functions the Python shares verbatim with
// verify_d5_bonferroni.py (parsing, outward float sums, Bernstein conversion, de Casteljau split
// and clip, mvt_upper, exact polynomials) are called from the D5 port (namespace d5), not copied.
// Verifier identity: the "verifier_sha256" fields of receipts and component records hold the
// SHA-256 of the verifier source manifest, including the shared D5 and numerical code.
#pragma once
#include <array>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "../D5/d5.hpp"

namespace d7 {

using py::Arb;
using py::Block;
using py::Matrix;
using py::Poly;
using py::Q;
using py::QT3;
using py::T3;

extern const char* VERIFIER_VERSION;  // "d7-bonferroni-v1"
extern const char* CERT_TYPE;         // "d7_coupled_nested_bonferroni_v1"

// Module-level environment of the Python file: ctx.dps = 65 and the binary64 array check.
void init_module();
// The C++ analog of python -O: a build with NDEBUG is refused ("run without -O").
bool built_with_ndebug();
void require_no_ndebug();

// type(exc).__name__: the exception class name without a module path ("json.decoder.JSONDecodeError" -> "JSONDecodeError").
std::string short_type_name(const char* type_name);

// ---- exact polynomials specific to n = 7
std::vector<Poly> gegenbauer_7d_rat(long D);
using Key3 = std::array<long, 3>;
using Dict3 = std::map<Key3, Q>;
Dict3 build_Q_k_3d_rat(long k);
QT3 build_RB_monomial_3d(const Block& blk, long deg);

// ---- exact 200-bit Arb D7 geometry
Arb V7_arb(const Arb& R);
std::vector<Arb> S7_poly_coeffs_arb(const Arb& R);
Arb S7_point_arb(const Arb& d, const Arb& R);
Arb G7_arb(const Arb& h, const Arb& x, const Arb& R);
Arb G7_endpoint_arb(const Arb& h, long sgn, const Arb& R);
Arb H7_arb(const Arb& h, const Arb& x, const Arb& R);
Arb H7_endpoint_arb(const Arb& h, long sgn, const Arb& R);
Arb Pi7_2_arb_point(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R);
std::optional<std::array<Arb, 3>> Pi7_2_grad_arb_box(const Arb& d1, const Arb& d2, const Arb& u, const Arb& R);
double Pi7_2_lower_corner_f64(double d1_hi, double d2_hi, double u_lo, const Arb& R);
double Pi7_2_upper_corner_f64(double d1_lo, double d2_lo, double u_hi, const Arb& R);

// ---- condition (D)
js::Value verify_condition_D(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs,
                             const std::vector<Matrix>& As, const std::vector<Q>& z, const std::vector<Q>& c_Bs);

// ---- condition (P), by components
struct PRect {
    QT3 C;
    std::array<Q, 6> root;  // d1_lo, d1_hi, d2_lo, d2_hi, u_lo, u_hi
};
PRect build_P_rect(const Arb& R, const std::vector<Q>& shells, const Q& d_end_basis, const std::vector<long>& rs, long D,
                   const std::vector<Matrix>& As, const std::vector<Poly>& H_Bs, long s1, long s2);
std::vector<std::pair<Q, Q>> split_interval(const Q& lo, const Q& hi, long n);
struct PResult { long boxes = 0; double max_ub = 0; long mvt_closed = 0; };
PResult verify_P_box(const Arb& R, const QT3& C_rat, const std::array<Q, 6>& box, long s1, long s2);

// ---- condition (T_b), by components
double pi7_3_ub_arb_on_u_box(double d1, double d2, double d3, double a_lo, double a_hi, double b_lo, double b_hi, double c_lo,
                             double c_hi, const Arb& R, const Arb& R_sq, std::optional<double> target_ub = std::nullopt);
double legal_threshold_lower(double y_hi, double c_lo);
bool check_radial_pocket_on_u_box(double poly_ub, double d_lo, double d_hi, double a_lo, double a_hi, double b_lo, double b_hi,
                                  double c_lo, double c_hi, const Arb& R, const Arb& R_sq, long max_rad_nodes = 120);
struct TShell {
    QT3 C_b;
    Q d_lo, d_hi, umax, umax_box;
};
TShell build_T_shell(const std::vector<Q>& shells, const std::vector<long>& degs, const std::vector<QT3>& RB_tensors, long b);
struct TResult {
    long boxes = 0, active_pocket_checks = 0, pocket_closed = 0;
    double max_zero_region_ub = 0;
    bool skipped_unsorted_root = false;
};
TResult verify_T_box(const Arb& R, const Arb& R_sq, const QT3& C_b, const Q& d_lo_fr, const Q& d_hi_fr, const std::array<Q, 6>& box, long b);

// ---- certificate
struct Cert {
    std::string path, sha256;
    js::Value data;
    Q R_sq;
    std::vector<Q> shells;
    Q d_end_basis;
    std::vector<long> degs;
    long D = 0;
    std::vector<long> rs;
    Matrix M0;
    std::vector<Matrix> As;
    std::vector<Q> z;
    Q t;
    std::vector<Block> Bs;
    Q claimed_U7, claimed_dens;
};
// json.loads of the certificate with duplicate fields and floating-point literals rejected.
js::Value load_certificate_json(const std::string& payload);
Cert parse_certificate(const std::string& cert_path);
// Returns (cell volume lower bound, density enclosure); raises on a failed claim.
std::pair<Arb, Arb> density_check(const Q& R_sq_fr, const Q& cap, const Q& claim);

// ---- components
struct Comp {
    char kind = 'P';        // 'P': s1, s2, i1, i2, iu   'T': b, ia, ib, ic
    std::vector<long> idx;
};
std::vector<Comp> component_list(const Cert& cert, long n_pd, long n_pu, long n_t);
js::Value comp_json(const Comp& c);           // ["P", 0, 0, 0, 0, 0]
std::string comp_list_repr(const Comp& c);    // "['P', 0, 0, 0, 0, 0]"
std::string comp_tuple_repr(const Comp& c);   // "('P', 0, 0, 0, 0, 0)"
std::string comp_file_name(const Comp& c);    // "P_0_0_0_0_0.json"

// The module-level _CTX of the Python file, one per process.
struct Context {
    Cert cert;
    Arb R, R_sq;
    std::vector<Poly> H_Bs;
    std::vector<Q> c_Bs;
    std::vector<QT3> RB;
    long n_pd = 1, n_pu = 4, n_t = 4;
    std::map<std::pair<long, long>, PRect> P_rects;
    std::map<long, TShell> T_shells;
    std::string verifier_sha256;
};
// Path and SHA-256 of the C++ source that plays the role of verify_d7_bonferroni.py.
std::string verifier_sha256_now();
void init_context(Context& ctx, const std::string& cert_path, long n_pd, long n_pu, long n_t);
// One component through the same functions as the verifier. Returns the record without the
// "seconds" and worker fields' siblings reordered: component, box, status, result fields, seconds,
// worker_certificate_sha256, worker_verifier_sha256.
js::Value run_component(Context& ctx, const Comp& comp);
// (C_rat or C_b, box) of a component; the second part is the six box endpoints.
std::array<Q, 6> component_box(Context& ctx, const Comp& comp);

// ---- whole certificate
struct VerifyOptions {
    std::string out_dir;          // empty: no checkpoint records
    bool have_out = false;
    bool resume = false;
    long jobs = 1, n_pd = 1, n_pu = 4, n_t = 4;
    bool verbose = true;
    // SHA-256 of other verifiers whose component records --resume may reuse (the fast tier's shipped
    // records come from the earlier Python verifier, see earlier_verifier.hpp). Empty: only this
    // C++ source's records.
    std::vector<std::string> foreign_verifier_sha256;
};
js::Value verify_certificate(const std::string& cert_path, const VerifyOptions& options);

}  // namespace d7
