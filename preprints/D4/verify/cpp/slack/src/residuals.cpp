// verify_margins.py baseline_context, and assemble_residuals.py (credit, context, assemble).
#include <algorithm>

#include "assemble.hpp"
#include "d4common.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "slack.hpp"
#include "stage_model.hpp"
#include "util.hpp"

namespace d4s {

namespace os = d4::os;

namespace {
Q qmax(const std::vector<Q>& v) {
    if (v.empty()) throw py::ValueError("max() arg is an empty sequence");
    Q m = v[0];
    for (size_t i = 1; i < v.size(); i++)
        if (v[i] > m) m = v[i];
    return m;
}

long comb2(long n) { return n * (n - 1) / 2; }

}  // namespace

// ---------------------------------------------------------------- verify_margins.baseline_context
Context baseline_context() {
    const Paths& P = paths();
    Receipts rc = check_receipts(P.run, P.envelope);
    const std::string &old_dir = rc.old_dir, &new_dir = rc.new_dir;
    const js::Value& incumbent = rc.candidate;
    js::Value manifest = read_relocated(util::join(P.run, "checks/MANIFEST.json")).at("canonical_inputs");
    // matches_manifest(Path("verify/truncated_cell/bern.py")): the recorded entry is compared with the constants of the former file. The
    // check that the imported bern module is that file has no C++ analog: the C++ links its own hardened Bernstein code.
    matches_former_input(manifest.at("verify/truncated_cell/bern.py"), "verify/truncated_cell/bern.py");
    ExactInputs ex = exact_inputs(old_dir);
    Kernel kernel = kernel_data(incumbent);
    auto feat = radial_features(incumbent);
    std::vector<Q> charges_new = compare_certs(read_relocated(P.cert), incumbent).second;
    std::vector<Q> counts;
    for (const auto& kv : coupled(incumbent, charges_new, ex.recorded)) counts.push_back(kv.first);
    Q theta = fr_of(incumbent.at("theta"));
    Q pair_floor = saved_pair_floor(read_relocated(util::join(new_dir, "order_stat/CC27_mid.verified.json")).at("pair_check"), false);
    auto refined = typed_refinement(old_dir, ex.prefix, true);
    Inputs inputs;
    inputs.base = ex.levels;
    inputs.prefix = refined.first;
    inputs.original = ex.prefix;
    inputs.theta = theta;
    inputs.kernel = kernel;
    inputs.features = feat.first;
    inputs.poly = feat.second;
    inputs.tuned_counts = counts;
    inputs.charges = charges_new;
    inputs.saved = pair_floor;
    auto split = apply_split(inputs.base, inputs.prefix, inputs.original, inputs.theta, inputs.kernel, inputs.features, inputs.poly, inputs.tuned_counts,
                             inputs.charges, inputs.saved);
    Q old_level = maximum(split.first).value;
    js::Value sealed = read_relocated(pjoin(P.schur, "fixed-receipt-5491/REASSEMBLY.json"));
    {
        const js::Value& strongest = sealed.at("strongest");
        bool ok = js::equal(sealed.at("status"), js::Value::str("PASS")) && old_level == fr_of(strongest.at("L"));
        if (ok) {
            js::Value described = describe(split.first, old_level);
            ok = js::equal(described.at("density_interval"), strongest.at("density_interval"));
        }
        require_t(ok, "5522 baseline does not reconstruct");
    }
    Context out;
    out.old_dir = old_dir;
    out.inputs = inputs;
    out.typed = refined.second;
    out.old_level = old_level;
    return out;
}

// ---------------------------------------------------------------- assemble_residuals.py
namespace {
const std::vector<std::pair<Q, Q>> make_panels() {
    const Q near = d4::assemble::R_N(), compact = d4::assemble::R_1(), shell = d4::assemble::R_2();
    return {{Q(2), near}, {near, WIDE_MID}, {WIDE_MID, compact}, {shell, MID}, {MID, std::get<1>(INTERVALS.back())}};
}
std::vector<std::pair<int, int>> make_keys() {
    std::vector<std::pair<int, int>> keys;
    for (int a = 0; a < 5; a++)
        for (int b = a; b < 5; b++) keys.push_back({a, b});
    return keys;
}
}  // namespace

const std::vector<std::pair<Q, Q>> PANELS = make_panels();
const std::vector<std::pair<int, int>> PANEL_KEYS = make_keys();

Q panel_credit(const std::vector<long>& populations, const Q& uniform, const std::map<std::pair<int, int>, Q>& floors) {
    bool ok = populations.size() == PANELS.size();
    for (long s : populations) ok = ok && s >= 0;
    require_v(ok, "invalid CC27 panel populations");
    Q total(0);
    for (const auto& key : PANEL_KEYS) {
        long count = key.first == key.second ? comb2(populations[(size_t)key.first]) : populations[(size_t)key.first] * populations[(size_t)key.second];
        auto it = floors.find(key);
        total += Q(count) * (it == floors.end() ? uniform : it->second);
    }
    long sum = 0;
    for (long s : populations) sum += s;
    require_v(total >= Q(comb2(sum)) * uniform, "invalid panel credit");
    return total;
}

std::pair<Inputs, Q> residual_context() {
    Context ctx = baseline_context();
    Inputs inputs = ctx.inputs;
    static const Q credit = incremental_credit(read_floors(), ctx);
    inputs.prefix.at(22) = inputs.prefix.at(22) - credit;
    auto split = apply_split(inputs.base, inputs.prefix, inputs.original, inputs.theta, inputs.kernel, inputs.features, inputs.poly,
                             inputs.tuned_counts, inputs.charges, inputs.saved);
    return {inputs, maximum(split.first).value};
}

Assembly assemble(const Inputs& in, const Q* uniform_arg, const std::map<std::pair<int, int>, Q>* floors_arg, const Q& prefix_gain, bool verify,
                  const Q* sealed_cut) {
    const Q& theta = in.theta;
    const Q uniform = uniform_arg ? *uniform_arg : in.saved;
    const std::map<std::pair<int, int>, Q> no_floors;
    const std::map<std::pair<int, int>, Q>& floors = floors_arg ? *floors_arg : no_floors;
    bool ok = in.saved <= uniform;
    for (const auto& kv : floors) {
        bool known = std::find(PANEL_KEYS.begin(), PANEL_KEYS.end(), kv.first) != PANEL_KEYS.end();
        ok = ok && known && kv.second >= uniform;
    }
    ok = ok && prefix_gain >= Q(0);
    require_v(ok, "invalid supplemental floor or gain");
    std::vector<Q> prefix = in.prefix;
    prefix[22] = prefix[22] - prefix_gain;
    Q count_credit = count_floor(27, in.kernel);
    Q uniform_total = Q(comb2(27)) * uniform;
    const Q SHELL = d4::assemble::R_2();
    Arb shell_value = os::S_arb(SHELL), mid_value = os::S_arb(MID);

    auto deletion = [&](const Q& cut) { return os::arb_from_fr(prefix[22]) + shell_value + os::S_arb(cut); };

    struct MixedRow {
        Arb value;
        js::Value coverage;
        Q spent;
    };
    auto mixed = [&](const Q& cut, bool check) {
        std::vector<MixedRow> rows;
        for (int wide_high = 0; wide_high < 4; wide_high++) {
            auto vc = radial_corner(22, wide_high, prefix[22], theta, in.kernel, in.features, in.poly, {Panel{SHELL, MID, "left"}, Panel{MID, cut, "right"}}, check);
            Q spent = panel_credit({22, 3 - wide_high, wide_high, 1, 1}, uniform, floors);
            rows.push_back({vc.first - os::arb_from_fr(spent), vc.second, spent});
        }
        return rows;
    };

    const long grid = CUT_GRID;
    const Q lower = Q::parse("2.44"), upper = Q::parse("2.449489742783178");
    auto to_int = [&](const Q& x) -> long {
        Q t = x * Q(grid);
        fmpz_t z;
        fmpz_init(z);
        fmpz_tdiv_q(z, fmpq_numref(t.v), fmpq_denref(t.v));
        long r = fmpz_get_si(z);
        fmpz_clear(z);
        return r;
    };
    long left = to_int(lower), right = to_int(upper);
    require_v(Q(left, grid) == lower && Q(right, grid) == upper && upper.pow(2) < Q(6) && Q(6) < PANELS.back().second.pow(2), "inexact or nonphysical cutoff grid");
    Q cut;
    if (sealed_cut) {
        cut = *sealed_cut;
    } else {
        while (right - left > 1) {
            long probe = (left + right) / 2;
            Q c(probe, grid);
            std::vector<Q> ends;
            for (const MixedRow& r : mixed(c, false)) ends.push_back(endpoint(r.value, true));
            Q score = qmax(ends);
            if (os::arb_from_fr(score) < deletion(c)) left = probe;
            else right = probe;
        }
        cut = Q(left, grid);
    }
    require_v(MID < cut && cut < upper && cut.pow(2) < Q(6), "bad physical cutoff");
    std::vector<MixedRow> mixed_rows = mixed(cut, verify);
    Q scale(21, 20);
    require_v(Q(0) < scale * theta && scale * theta <= Q(1), "invalid deletion/radial convex combination");
    Poly scaled_poly;
    for (const Q& term : in.poly) scaled_poly.push_back(scale * term);
    Arb outer = shell_value + os::arb_from_fr(evaluate(scaled_poly, SHELL));
    js::Value low_check = verify ? certify_endpoint(scaled_poly, Q(1), SHELL, MID, "left") : js::Value::null();
    std::map<int, Arb> low_scores;
    for (int count : {22, 23})
        low_scores[count] = os::arb_from_fr((Q(1) - scale * theta) * prefix[(size_t)count] +
                                            scale * (in.kernel.offset / Q(2) - count_credit - uniform_total + Q(count) * in.charges[0] + Q(25 - count) * in.charges[1])) +
                            2L * outer;
    // straddle: the row of mixed_rows with the largest upper endpoint (first on ties)
    size_t straddle = 0;
    {
        Q best = endpoint(mixed_rows[0].value, true);
        for (size_t i = 1; i < mixed_rows.size(); i++) {
            Q e = endpoint(mixed_rows[i].value, true);
            if (e > best) {
                best = e;
                straddle = i;
            }
        }
    }
    std::vector<std::pair<int, std::vector<std::pair<std::string, Arb>>>> cases;
    cases.push_back({22,
                     {{"both <= 2.41", low_scores.at(22)},
                      {"both >= 2.41", os::arb_from_fr(prefix[22]) + 2L * mid_value},
                      {"straddle 2.41, larger <= cut", mixed_rows[straddle].value},
                      {"larger >= cut", deletion(cut)}}});
    cases.push_back({23, {{"both <= 2.41", low_scores.at(23)}, {"larger >= 2.41", os::arb_from_fr(prefix[23]) + shell_value + mid_value}}});
    Assembly out;
    for (const auto& c : cases) {
        std::vector<std::pair<std::string, Q>> row;
        for (const auto& kv : c.second) row.push_back({kv.first, endpoint(kv.second, true)});
        out.caps.push_back({c.first, row});
    }
    if (!(in.tuned_counts.size() == prefix.size() && prefix.size() == in.original.size())) throw py::ValueError("zip() arguments have different lengths");
    std::vector<Q> values;
    for (size_t i = 0; i < in.tuned_counts.size(); i++)
        values.push_back(in.tuned_counts[i] - count_credit - uniform_total + (Q(1) - theta) * (prefix[i] - in.original[i]));
    for (const auto& c : out.caps) {
        std::vector<Q> caps_values;
        for (const auto& kv : c.second) caps_values.push_back(kv.second);
        Q m = qmax(caps_values);
        if (m < values[(size_t)c.first]) values[(size_t)c.first] = m;
    }
    Branches branches = with_coupled(in.base, in.tuned_counts, in.charges.back());
    branch_at(branches, "M=27", "coupled compact prefix") = qmax(values);
    branch_at(branches, "M=28", "coupled compact prefix") =
        branch_at(branches, "M=28", "coupled compact prefix") - (count_floor(28, in.kernel) + Q(comb2(28)) * uniform);
    branch_at(branches, "M=25", "compact prefix") = qmax(prefix);
    branch_at(branches, "M=26", "compact prefix") = endpoint(os::arb_from_fr(qmax(prefix)) + shell_value, true);
    Maximum m = maximum(branches);
    out.L = m.value;
    out.winner = {m.group, m.label};
    out.counts_27 = values;
    out.branches = branches;
    out.prefix_25 = prefix;
    out.cut = cut;
    for (const MixedRow& r : mixed_rows) out.mixed_credits.push_back(r.spent);
    js::Value checks = js::Value::object();
    checks.set("both low", low_check);
    js::Value mixed_checks = js::Value::array();
    for (const MixedRow& r : mixed_rows) mixed_checks.push(r.coverage);
    checks.set("mixed", mixed_checks);
    out.endpoint_checks = checks;
    return out;
}

js::Value encoded_assembly(const Assembly& a) {
    js::Value out = js::Value::object();
    out.set("L", js::Value::str(a.L.str()));
    js::Value winner = js::Value::array();
    winner.push(js::Value::str(a.winner.first));
    winner.push(js::Value::str(a.winner.second));
    out.set("winner", winner);
    js::Value counts = js::Value::array();
    for (const Q& q : a.counts_27) counts.push(js::Value::str(q.str()));
    out.set("counts_27", counts);
    out.set("branches", branches_exact_json(a.branches));
    js::Value prefix = js::Value::array();
    for (const Q& q : a.prefix_25) prefix.push(js::Value::str(q.str()));
    out.set("prefix_25", prefix);
    out.set("cut", js::Value::str(a.cut.str()));
    js::Value caps = js::Value::object();
    for (const auto& c : a.caps) {
        js::Value row = js::Value::object();
        for (const auto& kv : c.second) row.set(kv.first, js::Value::str(kv.second.str()));
        caps.set(std::to_string(c.first), row);
    }
    out.set("caps", caps);
    js::Value credits = js::Value::array();
    for (const Q& q : a.mixed_credits) credits.push(js::Value::str(q.str()));
    out.set("mixed_credits", credits);
    out.set("endpoint_checks", a.endpoint_checks);
    return out;
}

}  // namespace d4s
