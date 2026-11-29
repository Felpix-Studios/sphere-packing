// Mirrors verify/truncated_cell/verify_typed.py (with counts.py): the fail-closed checker for
// typed three-point certificates.
#pragma once
#include <array>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

#include "arbx.hpp"
#include "exact.hpp"
#include "json.hpp"
#include "rational.hpp"

namespace d4::typed {

using py::Q;
using exact::ExactCert;
using exact::Matrix;
using exact::Poly;

// verify_typed.Reject
struct Reject : std::runtime_error {
    explicit Reject(const std::string& m) : std::runtime_error(m) {}
};

void need(bool cond, const std::string& msg);

// counts.py
long pair_count(const std::vector<long>& n, int s, int t);
long triple_count(const std::vector<long>& n, int s1, int s2, int s3);

double float_up(const Q& x);
double float_down(const Q& x);

// verify_typed.load: the parsed certificate
struct Loaded {
    ExactCert ec;
    std::vector<Matrix> AR;
    std::vector<Q> lam, W;
    std::map<std::array<int, 2>, Q> beta;
    std::map<std::array<int, 3>, Q> kappa;
};
Loaded load(const js::Value& data);

// pair_tensor: coefficients C[a][i][j] in u^a td^i te^j, stored a-major with q x q blocks
struct PairTensor {
    int na = 0, q = 0;
    std::vector<Q> c;
    Q& at(int a, int i, int j) { return c[((size_t)a * (size_t)q + (size_t)i) * (size_t)q + (size_t)j]; }
    const Q& at(int a, int i, int j) const { return c[((size_t)a * (size_t)q + (size_t)i) * (size_t)q + (size_t)j]; }
};
PairTensor pair_tensor(ExactCert& ec, const std::vector<Matrix>& AR, const std::vector<long>& ks, int q,
                       const std::array<int, 2>& key);

Q tvar(const Q& lo, const Q& hi, const Q& d);
Q tau(const Q& d, const Q& e);
std::pair<Q, Q> S_bounds(const Q& d);
double pi_lower_float(const Q& d, const Q& e, const Q& u);

long weight_check(ExactCert& ec, const std::vector<Matrix>& AR, const std::vector<long>& ks, int q,
                  const std::vector<Q>& lam, int s, const Q& W, int max_depth = 60);

// Variants of pair_check the slack stages run by rewriting its source text (correlate.prove_pair_band: the u range starts at
// angle_low and ends at min(angle_high, tau); contact_bound.off_patch: u in [angle_low, angle_high] exactly and the d and e
// ranges are the stated spans, with the corner values of td, te taken from tvar). nullptr is the unmodified checker.
struct PairRegion {
    Q angle_low = Q(-1);
    bool has_high = false, high_is_min = false;
    Q angle_high;
    bool custom_box = false;
    Q near_lo, near_hi, wide_lo, wide_hi;
};

struct PairResult {
    long boxes = 0, closed = 0, grad_closed = 0, dropped = 0, arb_calls = 0;
    double worst_margin = 0.0;
    double seconds = 0.0;
};
PairResult pair_check(ExactCert& ec, const std::vector<Matrix>& AR, const std::vector<long>& ks, int q,
                      const std::vector<Q>& lam, long M, const std::array<int, 2>& key, const Q& beta,
                      long max_boxes = 8000000, int max_depth = 90, const PairRegion* region = nullptr,
                      const std::array<Q, 6>* proved_patch = nullptr);

struct TripleResult {
    long boxes = 0;
    double seconds = 0.0;
};
// dyadic_up(x) with 20 bits and exact_bernstein_root(R, box) of verify_typed.py (used by triple_check)
Q triple_dyadic_up(const Q& x);
exact::Tensor3 triple_bernstein_root(const exact::Tensor3& Rt, const std::array<std::array<Q, 2>, 3>& box);

TripleResult triple_check(ExactCert& ec, const std::array<int, 3>& key, const Q& kappa, long max_boxes = 6000000);

// run(cert_json, vectors_arg, out_json): prints what the Python prints, writes OUT.json on success.
// Throws Reject on any failed check.
js::Value run(const std::string& cert_json, const std::string& vectors_arg, const std::string& out_json);

int main_verify_typed(int argc, char** argv);

}  // namespace d4::typed
