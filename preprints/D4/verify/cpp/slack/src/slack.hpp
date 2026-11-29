// C++ port of the executed part of the slack-floor producer tree behind step 26 of verify/run_all.py
// (verify/graph/.../check_d4_slack.py and the source tree under
// completed/2026-11-24-optimization-audit/d4resume/proof/source). One unit per Python module; the
// Python module and function names are given in the comments of each definition.
#pragma once
#include <map>
#include <string>
#include <utility>
#include <vector>

#include "arbx.hpp"
#include "json.hpp"
#include "pyerr.hpp"
#include "rational.hpp"

namespace d4s {

using py::Arb;
using py::Q;
using Poly = std::vector<Q>;
using Matrix = std::vector<std::vector<Q>>;

// ---------------------------------------------------------------- errors
// tighten.require: raise SystemExit(f"FAIL: {message}") (message on stderr, exit status 1). Used by
// tighten, fixed_bounds and assemble_fixed.
[[noreturn]] void tighten_fail(const std::string& message);
inline void require_t(bool condition, const std::string& message) {
    if (!condition) tighten_fail(message);
}
// verify_margins.require (also imported by assemble_residuals, passage, fixed_passage, ...): ValueError.
inline void require_v(bool condition, const std::string& message) {
    if (!condition) throw py::ValueError(message);
}

// ---------------------------------------------------------------- locations
struct Paths {
    std::string pkg;        // package root (holds verify/ and data/)
    std::string work;       // verify/graph/work
    std::string G;          // work/active/g-a74ebb3957e4
    std::string slack;      // work/completed/2026-11-24-optimization-audit/d4resume/proof  (SLACK)
    std::string prior;      // work/completed/2026-11-25-checkpoint8-verification            (PRIOR of check_d4_slack)
    std::string root;       // slack/source                                                  (ROOT of tighten, reassemble_d4)
    std::string audit;      // root/work/active/g-be7e8e1fddc7/d4                            (stored stage results)
    std::string old;        // root/work/active/g-aa0defb93b9f/d4/cc27-mid                   (tighten.HERE)
    std::string schur;      // old/schur
    std::string residual;   // schur/residual-5555                                           (RES)
    std::string package;    // root/work/d4/simplified-truncated-voronoi/package             (tighten.PACKAGE)
    std::string canon;      // root/github-repo/preprints/D4                                 (CANON)
    std::string run;        // old/review-recovery/coordinator-replay-2                      (assemble_fixed.RUN)
    std::string data;       // package/data
    std::string envelope;   // old/depth-run/envelopes/refine-CC27_mid.json
    std::string cert;       // package/data/order_stat/CC27_mid.json                         (tighten.CERT)
    std::string recorded;   // package/data/recorded.json
};
// The package root is D4_PKG_ROOT, else four levels above the running binary (verify/cpp/slack/bin/NAME).
const Paths& paths();
void set_package_root(const std::string& root);   // tests

// pathlib helpers: Path(a) / b without touching the file system (duplicate slashes and '.' parts vanish).
std::string pjoin(const std::string& a, const std::string& b);
std::vector<std::string> pparts(const std::string& path);                 // Path(p).parts without the root part
std::string relative_to(const std::string& path, const std::string& base); // str(path.relative_to(base)); ValueError if not below
bool relative_to_ok(const std::string& path, const std::string& base);       // path.is_relative_to(base)

// ---------------------------------------------------------------- JSON readers
// assemble_fixed.read: json.loads(path.read_text(), object_pairs_hook=unique) and the object check;
// a repeated key is SystemExit("FAIL: duplicate JSON key: ...").
js::Value read_unique(const std::string& path);
// tighten.read: json.loads(path.read_text())
js::Value read_plain(const std::string& path);
// reassemble_d4.relocate(reader)(path): read_unique with the `<repo>/` relocation of the top-level
// "cert" and "candidate" strings onto the source root.
js::Value read_relocated(const std::string& path);
// json.loads(path.read_bytes())
js::Value read_bytes_json(const std::string& path);

// Fraction(x) for a decoded JSON value (int, bool, str, float; other types raise TypeError).
Q fr_of(const js::Value& value);

// The sealed MANIFEST entry of one of the Python verifier files of the November 24 package copy (relative is "verify/..."):
// its canonical path, size and SHA-256 must equal the constants that the files had. KeyError for any other name.
void matches_former_input(const js::Value& entry, const std::string& relative);

// ---------------------------------------------------------------- tighten.py
extern const std::vector<std::tuple<Q, Q, std::string>> INTERVALS;   // (lo, hi, alpha) of CC27_mid
std::vector<Q> charges(const js::Value& certificate);
std::pair<std::vector<Q>, std::vector<Q>> compare_certs(const js::Value& original, const js::Value& candidate);
Q evaluate(const Poly& poly, const Q& radius);
Q endpoint(const Arb& ball, bool upper);
Arb density(const Q& level);
std::vector<std::pair<Q, int>> coupled(const js::Value& original, const std::vector<Q>& radial_charges, const js::Value& recorded);

// replay.decimal_bracket(ball, digits)
std::vector<std::string> decimal_bracket(const Arb& ball, int digits);
// replay.checked_files(run): the 43 (folder, name, suffix) triples; the run folder must hold exactly them
struct CheckedFile {
    std::string folder, name, suffix;
};
std::vector<CheckedFile> checked_files(const std::string& run);

// ---------------------------------------------------------------- ordered branch tables
struct Row {
    std::string name;
    Q value;
};
struct Group {
    std::string name;
    std::vector<Row> rows;
};
using Branches = std::vector<Group>;
Q& branch_at(Branches& b, const std::string& group, const std::string& row);
const Q& branch_at(const Branches& b, const std::string& group, const std::string& row);
std::vector<Q> g_row_values(const Group& g);
js::Value branches_exact_json(const Branches& b);   // {group: {name: str(value)}}

// ---------------------------------------------------------------- legacy assemble.py (the copy in the source tree)
namespace legacy {
js::Value load_json(const std::string& path, bool relocate);
void check_log(const std::string& out, const std::string& name);
Q typed_level(const std::string& out, const std::string& data, const std::string& fam, int a, long M, const Q& hi_outer, bool relocate);
struct Radial {
    Q theta, t;
    std::vector<Q> ms;
};
struct IntervalSpec {
    Q lo, hi;
    std::string alpha;
};
Radial radial(const std::string& out, const std::string& data, const std::string& name, bool theta_one, const Q& dmax,
              const std::vector<IntervalSpec>& intervals, bool relocate);
}  // namespace legacy

// ---------------------------------------------------------------- fixed_bounds.py
struct Kernel {
    Matrix matrix;
    std::vector<Q> vector;
    Q offset, center0, dual_norm, slack;      // (matrix, vector, offset, center[0], direction[0], slack)
};
extern const Q MID, WIDE_MID;
constexpr long CUT_GRID = 1000000000000000L;   // 10**15

Q dot(const std::vector<Q>& first, const std::vector<Q>& second);
Q saved_pair_floor(const js::Value& stats, bool typed);
Poly derivative(const Poly& poly);
Arb cap_derivative(const Q& radius);
js::Value certify_endpoint(const Poly& poly, const Q& alpha, const Q& lo, const Q& hi, const std::string& side, int max_depth = 40);
std::pair<std::vector<Poly>, Poly> radial_features(const js::Value& candidate);
struct Panel {
    Q lo, hi;
    std::string side;
};
std::pair<Arb, js::Value> radial_corner(int count, int wide_high, const Q& prefix, const Q& theta, const Kernel& kernel,
                                        const std::vector<Poly>& features, const Poly& poly, const std::vector<Panel>& panels, bool verify);
struct SplitDetails {
    std::map<int, Q> maxima;       // {22: ..., 23: ...}
    Q witness;
    js::Value details;
};
SplitDetails split_bounds(const std::vector<Q>& prefix, const Q& theta, const Kernel& kernel, const std::vector<Poly>& features,
                          const Poly& poly, const std::vector<Q>& charges, const Q& credit, const Q& pair_credit);
struct TypedCorner {
    Q upper, lower, old;
    long corner0 = 0, corner1 = 0;   // corner_hi_counts
    long boxes = 0;
    Q both_low_lower, pair_credit;
};
// nullopt-like: returns false when a needed check is missing (Python returns None)
bool typed_corner(const js::Value& cert, int count, const js::Value& checks, bool pair_margin, TypedCorner& out);

// ---------------------------------------------------------------- price.py
std::pair<std::vector<Q>, int> solve_range(const Matrix& matrix, const std::vector<Q>& rhs);

// ---------------------------------------------------------------- assemble_fixed.py
extern const Q GATE;
struct Receipts {
    std::string old_dir, new_dir;
    js::Value original, candidate, comparison;
};
Receipts check_receipts(const std::string& run, const std::string& envelope);
struct ExactInputs {
    Branches levels;
    std::vector<Q> prefix;
    js::Value recorded;
    Q cap_shell;
};
ExactInputs exact_inputs(const std::string& old_dir);
Kernel kernel_data(const js::Value& candidate);
Q count_floor(long size, const Kernel& kernel);
Branches with_coupled(const Branches& base, const std::vector<Q>& by_count, const Q& last_charge);
struct Maximum {
    Q value;
    std::string group, label;
};
Maximum maximum(const Branches& branches);
js::Value describe(const Branches& branches, const Q& baseline);
struct TypedEvidence {
    int source = 0;
    Q cap_gain, pool_bound_gap;
    std::map<int, TypedCorner> eligible;    // source -> corner
};
std::pair<std::vector<Q>, std::map<int, TypedEvidence>> typed_refinement(const std::string& old_dir, const std::vector<Q>& prefix, bool pair_margin);
struct Inputs;
std::pair<Branches, js::Value> apply_split(const Branches& base, const std::vector<Q>& prefix, const std::vector<Q>& old_prefix, const Q& theta,
                                           const Kernel& kernel, const std::vector<Poly>& features, const Poly& poly,
                                           const std::vector<Q>& tuned_counts, const std::vector<Q>& charges, const Q& pair_floor);

// ---------------------------------------------------------------- verify_margins.py (baseline_context) and assemble_residuals.py
struct Inputs {
    Branches base;
    std::vector<Q> prefix, original;
    Q theta;
    Kernel kernel;
    std::vector<Poly> features;
    Poly poly;
    std::vector<Q> tuned_counts, charges;
    Q saved;
};
struct Context {
    std::string old_dir;
    Inputs inputs;
    std::map<int, TypedEvidence> typed;
    Q old_level;
};
Context baseline_context();
// assemble_residuals.context(): (inputs with the two supplemental prefix adjustments, incumbent level)
std::pair<Inputs, Q> residual_context();

// the panels of assemble_residuals
extern const std::vector<std::pair<Q, Q>> PANELS;
extern const std::vector<std::pair<int, int>> PANEL_KEYS;
Q panel_credit(const std::vector<long>& populations, const Q& uniform, const std::map<std::pair<int, int>, Q>& floors);

struct Assembly {
    Q L;
    std::pair<std::string, std::string> winner;
    std::vector<Q> counts_27;
    Branches branches;
    std::vector<Q> prefix_25;
    Q cut;
    // caps: {count: {label: Q}} in insertion order
    std::vector<std::pair<int, std::vector<std::pair<std::string, Q>>>> caps;
    std::vector<Q> mixed_credits;
    js::Value endpoint_checks;
};
// assemble(inputs, uniform=None, floors=None, prefix_gain=Fr(0), verify=True). `sealed_cut` non-null replaces the
// cutoff bisection (fixed_passage.sealed_assemble).
Assembly assemble(const Inputs& inputs, const Q* uniform, const std::map<std::pair<int, int>, Q>* floors, const Q& prefix_gain, bool verify,
                  const Q* sealed_cut = nullptr);
// json.loads(json.dumps(value, default=str, allow_nan=False)) of an assembly dictionary
js::Value encoded_assembly(const Assembly& a);


// ---------------------------------------------------------------- passage.py, fixed_passage.py, changed_witness.py, correlate.py, verify_cc27.py
extern const Q CUT;                       // restricted_000.CUT = 2449489742783177 / 10**15
extern const std::vector<Q> SHARES;       // (1, 21/23, 22/23)
// changed_witness.checked(name, filename): the guarded receipt below residual-5555
js::Value checked(const std::string& name, const std::string& filename = "result.json");
Q total(const js::Value& rows);           // correlate.total
Q read_uniform(const std::string& path, const Inputs& inputs);   // verify_cc27.read_uniform
js::Value incidence_23();                 // passage.incidence_23

struct Sealed {                           // the tuple context_at_cut returns, with `strict` as the sealed cutoff
    Inputs inputs;
    Q uniform, base_credit;
    Assembly base;
    js::Value incumbent;
    Q stop;
};
Assembly sealed_assemble(const Inputs& inputs, const Q& uniform, const Q& prefix_gain, bool verify);
Sealed context_at_cut(const js::Value& old);

struct Evaluation {
    Assembly assembly;
    Q credit22, credit23;
    std::vector<std::string> density_interval, gain_interval;
    std::string strict_15dp;
    bool beats_safeguard = false;
    Q M26, M27_a22, M27_a23;
};
class Joint {
public:
    Joint();
    Evaluation evaluate(const Q& credit22, const Q& credit23, bool verify = true) const;
    js::Value old, before, base;
    Inputs inputs;
    Q uniform, retained, base_level;
};
js::Value evaluation_json(const Evaluation& e);   // encoded(evaluate(...)): Fractions as strings

}  // namespace d4s
