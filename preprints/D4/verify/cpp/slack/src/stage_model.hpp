// Shared parts of the stage processes of step 26 (residuals, contacts, graph-anchor, shared00): the typed model of
// verify_margins.load_model, the angular panel tables of all_edges / refine_panels, the sealed typed checkers
// (correlate.prove_pair_band, all_edges.run_t_checker) and the witness evaluations of witnesses.py.
// Python modules are named in the comments of each definition.
#pragma once
#include <array>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "arbx.hpp"
#include "json.hpp"
#include "rational.hpp"
#include "slack.hpp"
#include "tcheck.hpp"
#include "typed.hpp"

namespace d4s {

namespace exact = d4::exact;
using Key2 = std::array<int, 2>;
using Key3 = std::array<int, 3>;
using Pt3 = std::array<Q, 3>;

// correlate.EDGES, KEYS, PAIR_SHARE; all_edges.PAIRS, CUTS
extern const std::array<Key2, 3> EDGES;
extern const std::vector<Key3> KEYS;
extern const std::vector<Key2> PAIRS;
extern const std::vector<Q> CUTS;
constexpr long PAIR_SHARE = 23;
extern const Q ZERO_TOP;   // no_overlap.ZERO_TOP = 5/16

std::string key_str(const Key3& key);   // "(0, 0, 1)"
std::string key_str(const Key2& key);

// ---------------------------------------------------------------- verify_margins.load_model
struct Model {
    js::Value cert;
    d4::typed::Loaded L;
    std::vector<long> ks;
    Model(js::Value c, d4::typed::Loaded l, std::vector<long> k) : cert(std::move(c)), L(std::move(l)), ks(std::move(k)) {}
    d4::exact::ExactCert& ec() { return L.ec; }
    int q() const { return (int)cert.at("q").as_i64(); }
    long M() const { return (long)cert.at("M").as_i64(); }
    const Q& lo(int i) const { return L.ec.lo[(size_t)i]; }
    const Q& hi(int i) const { return L.ec.hi[(size_t)i]; }
    const Q& lam(int i) const { return L.lam[(size_t)i]; }
    const Q& pair_old(const Key2& k) const { return L.beta.at(k); }       // loaded[4][key]
    const Q& triple_old(const Key3& k) const { return L.kappa.at(k); }    // loaded[5][key]
    d4::typed::PairTensor pair_tensor(const Key2& key) { return d4::typed::pair_tensor(L.ec, L.AR, ks, q(), key); }
};
std::unique_ptr<Model> load_model(int count);

// correlate.read_floors: {("pair", key): lower, ("triple", key): lower}
struct Floors {
    std::map<Key2, Q> pair;
    std::map<Key3, Q> triple;
};
Floors read_floors();
void uniform_controls();
void paid_floor_control();
void verify_uniform_pair(Model& model, const Key2& key, const Pt3& point, const Q& floor);
void verify_uniform_triple(Model& model, const Key3& key, const Pt3& point, const Q& floor);
Q incremental_credit(const Floors& floors, const Context& context);
// correlate.triple_domain
std::vector<std::pair<Q, Q>> triple_domain(Model& model, const Key3& key);

// ---------------------------------------------------------------- witnesses.py
Q determinant(const Pt3& point);
Q evaluate3(const exact::Tensor3& tensor, const Pt3& point);                  // witnesses.evaluate on a cube tensor
Q evaluate_pair(const d4::typed::PairTensor& tensor, const Pt3& point);       // witnesses.evaluate on pair_tensor
py::Arb pair_value(Model& model, const Key2& key, const Pt3& point);
py::Arb triple_value(Model& model, const Key3& key, const Pt3& point);

// ---------------------------------------------------------------- correlate.prove_pair_band and the panel tables
// correlate.prove_pair_band: the coverage dictionary {boxes, closed, grad_closed, dropped, arb_calls, worst_margin} or {boxes: 0, empty: true}
js::Value prove_pair_band(Model& model, const Key2& key, const Q& low, const Q& high, const Q& floor_value, long max_boxes = 200000);

struct Tri {
    Q lo, hi, extra;
};
using Tables = std::map<Key2, std::vector<Tri>>;
using CutConfig = std::map<Key2, std::vector<std::vector<std::string>>>;
// all_edges.read_panel_table
Tables read_panel_table(Model& model, const Floors& floors, const std::string& source, bool replay = false);
// refine_panels.domains, overlay, load_extras
std::vector<std::tuple<Key2, Q, Q>> panel_domains(Model& model, const CutConfig& config);
Tables overlay(const Tables& tables, const Tables& supplements);
Tables load_extras(Model& model, const Floors& floors, const js::Value& rows, bool replay, const CutConfig& config);
extern const CutConfig EXTRA_CUTS, POSITIVE_CUTS, TILING;
// contact_radius.panels
Tables panels(Model& model, const Floors& floors, bool replay = false);
// restricted_slabs.config, fund_joint.near_config, fund_joint.mixed_config
CutConfig old_config(long count);
CutConfig near_config(long count);
CutConfig mixed_config(Model& model);

// ---------------------------------------------------------------- all_edges.local_threshold and run_t_checker
struct LocalThreshold {
    double threshold;
    tcheck::OnBox on_box;
};
// factors: null means (1/PAIR_SHARE,) * 3
LocalThreshold local_threshold(Model& model, const Floors& floors, const Key3& key, const Tables& tables, const Q& gain,
                               const std::vector<int>& kept = {0, 1, 2}, const std::array<Q, 3>* factors = nullptr);
using FailedBox = std::vector<std::pair<Q, Q>>;
// run_t_checker(tensor, domain, threshold, on_box, max_boxes, failed_box); throws d4::typed::Reject when the check fails
long run_t_checker(const std::vector<double>& tensor, size_t degree_plus_1, const std::vector<std::pair<Q, Q>>& domain, double threshold,
                   const tcheck::OnBox& on_box, long max_boxes = 300000, std::vector<FailedBox>* failed = nullptr);
// the process-wide counters of rounding.instrument()
tcheck::Counts& rounding_counts();

// floats of exact tensors: np.vectorize(float_up)(exact_bernstein_root(R, domain))
std::vector<double> root_tensor_up(const exact::Tensor3& tensor, const std::vector<std::pair<Q, Q>>& domain);

}  // namespace d4s

namespace d4s {

// ---------------------------------------------------------------- no_overlap.py
using Domain = std::vector<std::pair<Q, Q>>;
struct CornerSet {
    size_t side = 0;                                                    // the tensors are side^3
    std::vector<std::pair<js::Value, std::vector<double>>> corners;     // (label, rounded tensor)
};
struct Case {
    Domain domain;
    std::vector<int> kept;
    CornerSet corners;
};
// no_overlap.specialized(loaded, floors, key, no_overlap, domain, factors=None, radii=None)
CornerSet specialized(Model& model, const Floors& floors, const Key3& key, const std::vector<int>& no_overlap, const Domain& domain,
                      const std::array<Q, 3>* factors = nullptr, const Domain* radii = nullptr);
void check_symmetry(Model& model, const Key3& key);
// no_overlap.prove(...): the proof dictionary; throws d4::typed::Reject when a corner fails
js::Value prove(Model& model, const Floors& floors, const Key3& key, const Tables& tables, const Q& gain, const std::vector<Case>& cases,
                std::vector<FailedBox>* failure = nullptr, const std::array<Q, 3>* factors = nullptr);

js::Value jq(const Q& q);                               // str(Fraction)
js::Value jint(long long x);
js::Value jlist(const std::vector<int>& v);
js::Value jkey(const Key3& k);
js::Value jkey(const Key2& k);
js::Value jpair(const Q& a, const Q& b);                // [str, str]
js::Value jdomain(const Domain& d);

}  // namespace d4s

namespace d4s {

// ---------------------------------------------------------------- contact_bound.py
Arb interval(const Q& lo, const Q& hi);                    // arb_fr(lo).union(arb_fr(hi))
Q lower_grid(const Arb& value);                           // Fr(floor(endpoint(value, False) * 10**8), 10**8)
Q upper_grid(const Arb& value);
// evaluate_interval on a dense row-major array of exact coefficients; vars[d] is the variable of axis d
Arb evaluate_interval(const std::vector<Q>& data, const std::vector<size_t>& shape, const std::vector<Arb>& vars);
std::pair<Q, Q> tau_majorants(const std::pair<Q, Q>& near, const std::pair<Q, Q>& wide);
// contact_bound.off_patch (key = (0, 1)) and the shared-00 variant (key = (0, 0), see shared00.complement)
js::Value off_patch(Model& model, const Key2& key, const std::pair<Q, Q>& stripe, const std::pair<Q, Q>& near, const std::pair<Q, Q>& wide,
                    const Q& pair_floor);

}  // namespace d4s

namespace d4s {
// correlate.save with HERE bound to the stage output folder: the file must lie below `out_dir`, end in .json and not exist;
// it is created exclusively and holds json.dump(value, indent=2, default=str, allow_nan=False) and a newline.
void save_result(const std::string& out_dir, const std::string& file, const js::Value& value);
}  // namespace d4s
