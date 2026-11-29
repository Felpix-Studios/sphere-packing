// Port of the residuals stage of step 26: replay_joint.run(out, contact-next-1/result.json) with replay_5555.run,
// restricted_slabs.replay/check_marked/proof_for/sum_credit, fixed_passage.passage, verify_cc27.verify, uniform_23.py,
// coupled_stage.marked_credit, refine.lower_credit, verify_margins.check_target, all_edges.prove_all_edges,
// no_overlap.build_cases, contact_radius.build and fund_joint.prove_mixed.
#include <algorithm>
#include <cmath>
#include <set>

#include "assemble.hpp"
#include "d4common.hpp"
#include "exact.hpp"
#include "layers.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4s {

namespace typed = d4::typed;
namespace os = d4::os;
using py::Arb;

namespace {
bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }
bool eq_int(const js::Value& v, long long n) { return v.is_int() && v.as_i64() == n; }
bool eq_true(const js::Value& v) { return v.is_bool() && v.b; }

Key3 key3_of(const js::Value& v, const char* error = "invalid key") {
    if (!v.is_array() || v.size() != 3) throw py::ValueError(error);
    Key3 k{};
    for (size_t i = 0; i < 3; i++) {
        if (!v.arr[i].is_int()) throw py::ValueError(error);
        k[i] = (int)v.arr[i].as_i64();
    }
    return k;
}
Key2 key2_of(const js::Value& v, const char* error = "invalid key") {
    if (!v.is_array() || v.size() != 2) throw py::ValueError(error);
    Key2 k{};
    for (size_t i = 0; i < 2; i++) {
        if (!v.arr[i].is_int()) throw py::ValueError(error);
        k[i] = (int)v.arr[i].as_i64();
    }
    return k;
}
// "0,0,1" -> key
std::vector<int> key_text(const std::string& s) {
    std::vector<int> out;
    size_t i = 0;
    while (true) {
        size_t j = s.find(',', i);
        std::string piece = s.substr(i, j == std::string::npos ? std::string::npos : j - i);
        if (piece.empty()) throw py::ValueError("invalid literal for int() with base 10: ''");
        size_t used = 0;
        int v = std::stoi(piece, &used);
        if (used != piece.size()) throw py::ValueError("invalid literal for int() with base 10: '" + piece + "'");
        out.push_back(v);
        if (j == std::string::npos) break;
        i = j + 1;
    }
    return out;
}
std::string key_join(const Key3& k) { return std::to_string(k[0]) + "," + std::to_string(k[1]) + "," + std::to_string(k[2]); }
std::string key_join2(const Key2& k) { return std::to_string(k[0]) + "," + std::to_string(k[1]); }

js::Value failed_json(const std::vector<FailedBox>& failed) {
    js::Value a = js::Value::array();
    for (const FailedBox& box : failed) {
        js::Value b = js::Value::array();
        for (const auto& p : box) b.push(jpair(p.first, p.second));
        a.push(b);
    }
    return a;
}

std::string read_file_exact(const std::string& path) { return util::read_file(path); }

// ---------------------------------------------------------------- all_edges.prove_all_edges, no_overlap.build_cases, contact_radius.build
js::Value prove_all_edges(Model& model, const Floors& floors, const Key3& key, const Tables& tables, const Q& gain, long max_boxes = 300000,
                          std::vector<FailedBox>* failed = nullptr) {
    require_v(std::find(KEYS.begin(), KEYS.end(), key) != KEYS.end() && gain > Q(0) && gain <= Q::parse("0.001"), "invalid all-edge target");
    Domain domain = triple_domain(model, key);
    LocalThreshold lt = local_threshold(model, floors, key, tables, gain);
    std::vector<double> tensor = root_tensor_up(model.ec().R_tensor(key), domain);
    long boxes = run_t_checker(tensor, (size_t)model.ec().R_tensor(key).n, domain, lt.threshold, lt.on_box, max_boxes, failed);
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("key", jkey(key));
    r.set("joint_gain", jq(gain));
    r.set("boxes", jint(boxes));
    r.set("multiplicity", jint(typed::triple_count({22, 3}, key[0], key[1], key[2])));
    return r;
}

std::vector<Case> build_cases(Model& model, const Floors& floors, const Key3& key, const std::array<Q, 3>* factors) {
    Domain domain = triple_domain(model, key);
    bool ok = true;
    for (const auto& band : domain) ok = ok && band.first < ZERO_TOP && ZERO_TOP < band.second;
    require_v(ok, "zero-overlap split misses domain");
    std::vector<Case> rows;
    for (unsigned mask = 0; mask < 8; mask++) {
        bool flags[3] = {(mask & 4u) != 0, (mask & 2u) != 0, (mask & 1u) != 0};
        if ((key == Key3{0, 0, 0} || key == Key3{1, 1, 1}) && !(flags[0] >= flags[1] && flags[1] >= flags[2])) continue;
        Case c;
        std::vector<int> zeros;
        for (size_t axis = 0; axis < 3; axis++) {
            c.domain.push_back(flags[axis] ? std::make_pair(domain[axis].first, ZERO_TOP) : std::make_pair(ZERO_TOP, domain[axis].second));
            (flags[axis] ? zeros : c.kept).push_back((int)axis);
        }
        if (key[0] == key[2] && factors) require_v((*factors)[0] == (*factors)[1] && (*factors)[1] == (*factors)[2], "radial-case symmetry needs equal edge weights");
        c.corners = specialized(model, floors, key, zeros, c.domain, factors);
        rows.push_back(std::move(c));
    }
    return rows;
}

const Key3 CONTACT_KEY = {0, 1, 1};
std::vector<Case> build_contact(Model& model, const Floors& floors, const std::array<Q, 3>* factors, js::Value& drops) {
    static const std::vector<std::pair<Q, Q>> SPLITS = {{Q(35, 64), Q::parse("2.10")}, {Q(9, 16), Q::parse("2.13")}, {Q(19, 32), Q::parse("2.21")}};
    Domain domain = triple_domain(model, CONTACT_KEY);
    std::vector<std::pair<Q, Q>> base_radii;
    for (int index : CONTACT_KEY) base_radii.push_back({model.lo(index), model.hi(index)});
    std::vector<Case> cases;
    drops = js::Value::array();
    for (unsigned mask = 0; mask < 8; mask++) {
        bool flags[3] = {(mask & 4u) != 0, (mask & 2u) != 0, (mask & 1u) != 0};
        Domain panes;
        std::vector<int> zeros, kept;
        for (size_t axis = 0; axis < 3; axis++) {
            panes.push_back(flags[axis] ? std::make_pair(domain[axis].first, ZERO_TOP) : std::make_pair(ZERO_TOP, domain[axis].second));
            (flags[axis] ? zeros : kept).push_back((int)axis);
        }
        if (zeros.empty() || flags[2]) {
            Case c;
            c.domain = panes;
            c.kept = kept;
            c.corners = specialized(model, floors, CONTACT_KEY, zeros, panes, factors);
            cases.push_back(std::move(c));
            continue;
        }
        std::vector<Q> cuts = {ZERO_TOP};
        for (const auto& s : SPLITS) cuts.push_back(s.first);
        cuts.push_back(domain[2].second);
        bool ordered = true;
        for (size_t i = 0; i + 1 < cuts.size(); i++) ordered = ordered && cuts[i] < cuts[i + 1];
        require_v(ordered, "bad contact partition");
        for (size_t b = 0; b + 1 < cuts.size(); b++) {
            Domain sub = {panes[0], panes[1], {cuts[b], cuts[b + 1]}};
            if (b == 0) {
                Case c;
                c.domain = sub;
                c.kept = kept;
                c.corners = specialized(model, floors, CONTACT_KEY, zeros, sub, factors);
                cases.push_back(std::move(c));
                continue;
            }
            const Q& divider = SPLITS[b - 1].second;
            const Q &lo = base_radii[2].first, &hi = base_radii[2].second;
            require_v(lo < divider && divider < hi && typed::tau(divider, divider) < cuts[b], "contact justification does not exclude both low radii");
            std::array<std::pair<Q, Q>, 2> wide = {std::make_pair(lo, divider), std::make_pair(divider, hi)};
            js::Value drop = js::Value::object();
            drop.set("angle_23", jpair(cuts[b], cuts[b + 1]));
            js::Value excluded = js::Value::array();
            excluded.push(jpair(wide[0].first, wide[0].second));
            excluded.push(jpair(wide[0].first, wide[0].second));
            drop.set("excluded_wide_radii", excluded);
            drop.set("exact_tau_upper", jq(typed::tau(divider, divider)));
            drops.push(drop);
            for (const auto& fs : std::vector<std::pair<int, int>>{{0, 1}, {1, 0}, {1, 1}}) {
                Domain radii = {base_radii[0], wide[(size_t)fs.first], wide[(size_t)fs.second]};
                Case c;
                c.domain = sub;
                c.kept = kept;
                c.corners = specialized(model, floors, CONTACT_KEY, zeros, sub, factors, &radii);
                cases.push_back(std::move(c));
            }
        }
    }
    return cases;
}

// ---------------------------------------------------------------- verify_cc27.py and price_cc27.load_cc27
struct Cc27 {
    long degree = 0, radial = 0;
    Q dmax, theta;
    std::vector<d4::exact::Matrix> matrices;
};

Cc27 load_cc27() {
    const Paths& P = paths();
    Receipts rc = check_receipts(P.run, P.envelope);
    const js::Value& cert = rc.candidate;
    Cc27 c;
    c.degree = cert.at("D").as_i64();
    c.radial = cert.at("r").as_i64();
    c.dmax = fr_of(cert.at("dmax"));
    c.theta = fr_of(cert.at("theta"));
    for (const js::Value& block : cert.at("A").arr) {
        d4::exact::Matrix m;
        for (const js::Value& row : block.arr) {
            std::vector<Q> r;
            for (const js::Value& v : row.arr) r.push_back(fr_of(v));
            m.push_back(r);
        }
        c.matrices.push_back(m);
    }
    require_v(c.degree == 12 && c.radial == 4 && c.dmax == PANELS.back().second && c.theta > Q(0) && c.theta < Q(1) && c.dmax * c.dmax < Q(8),
              "unexpected CC27 scale or degree");
    bool ok = (long)c.matrices.size() == c.degree + 1;
    for (const auto& block : c.matrices) {
        ok = ok && (long)block.size() == c.radial + 1;
        for (const auto& row : block) ok = ok && (long)row.size() == c.radial + 1;
        for (size_t i = 0; ok && i < block.size(); i++)
            for (size_t j = 0; ok && j < block[i].size(); j++) ok = block[i][j] == block[j][i];
    }
    require_v(ok, "unexpected CC27 matrix widths or symmetry");
    return c;
}

// verify_cc27.verify(data, floor) with panels None; returns the receipt dictionary
js::Value verify_cc27(const Cc27& d, const Q& floor_value) {
    require_v(floor_value > Q(0) && floor_value < Q::parse("0.001"), "invalid rational CC27 floor");
    const long box_budget = 1200000;
    const int depth_budget = 81;
    os::PairPanels panels{Q(2), d.dmax, Q(2), d.dmax, floor_value};
    os::PairInfo info = os::verify_pair_inequality(d.matrices, (int)d.degree, (int)d.radial, d.dmax, d.theta, box_budget, depth_budget, &panels);
    js::Value report = js::Value::object();
    report.set("closed", jint(info.closed));
    report.set("grad_closed", jint(info.grad_closed));
    report.set("dropped", jint(info.dropped));
    report.set("arb_calls", jint(info.arb_calls));
    report.set("worst_margin", js::Value::real(info.worst_margin));
    Q slack = saved_pair_floor(report, false);
    long boxes = 2 * (info.closed + info.dropped) - 1;
    require_v(boxes >= 1 && boxes <= 2 * box_budget + 1, "invalid complete CC27 tree size");
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("panels", js::Value::null());
    js::Value domains = js::Value::array();
    domains.push(jpair(Q(2), d.dmax));
    domains.push(jpair(Q(2), d.dmax));
    r.set("domains", domains);
    r.set("floor", jq(floor_value));
    r.set("boxes", jint(boxes));
    r.set("optional_closure_slack", jq(slack));
    r.set("coverage", report);
    return r;
}

js::Value read_guarded(const std::string& path_in) {
    const Paths& P = paths();
    std::string path = util::resolve(path_in);
    require_v(relative_to_ok(path, pjoin(P.schur, "residual-5555")), "wrong isolated guarded input");
    js::Value contents = read_relocated(path), job = read_relocated(util::join(util::parent(path), "job.json"));
    require_v(js::equal(contents.at("status"), job.at("status")) && eq_str(job.at("status"), "PASS") && eq_int(job.at("child_returncode"), 0) &&
                  js::equal(job.at("unresolved_pids"), js::Value::array()),
              "guard or exact comparison is not terminal PASS");
    return contents;
}

std::string residual_dir() { return pjoin(paths().schur, "residual-5555"); }

// ---------------------------------------------------------------- replay_5555.run (the part reached by the stage: output is a file)
void replay_5555(const std::string& output_file, const std::string& final_path) {
    const Paths& P = paths();
    auto ctx = residual_context();
    Inputs& inputs = ctx.first;
    const Q& incumbent = ctx.second;
    require_v(assemble(inputs, nullptr, nullptr, Q(0), true).L == incumbent, "prior 5558 global receipt did not reproduce");
    const std::string cc27 = pjoin(residual_dir(), "cc27-uniform-3e7/result.json");
    Q uniform = read_uniform(cc27, inputs);
    js::Value proof = verify_cc27(load_cc27(), uniform);
    require_v(js::equal(proof, read_relocated(cc27).at("pair")), "unchanged CC27 outward coverage did not reproduce");
    std::unique_ptr<Model> loaded = load_model(22);
    Floors floors = read_floors();
    js::Value record = read_guarded(final_path);
    const js::Value* radial_flag = record.get("use_radial_contact_011");
    const bool radial_contact = radial_flag && eq_true(*radial_flag);
    Tables tables;
    if (radial_contact || util::basename(util::parent(util::resolve(final_path))) == "contact-1") {
        tables = panels(*loaded, floors, true);
    } else {
        Tables base = read_panel_table(*loaded, floors, pjoin(residual_dir(), "all-edges-1/panels.json"), true);
        js::Value extra = read_guarded(pjoin(residual_dir(), "refine-panels-1/extras.json"));
        tables = overlay(base, load_extras(*loaded, floors, extra.at("rows"), true, EXTRA_CUTS));
    }
    std::map<Key3, std::array<Q, 3>> factors;
    const bool have_shares = record.get("shares") != nullptr;
    if (have_shares) {
        std::vector<Q> shares;
        const js::Value& s = record.at("shares");
        for (const js::Value& v : s.arr) shares.push_back(fr_of(v));
        factors = allocate(shares);
    }
    const js::Value& rows = record.at("proved");
    {
        std::set<Key3> seen;
        for (const js::Value& row : rows.arr) seen.insert(key3_of(row.at("key"), "incomplete matched triple list"));
        require_v(rows.size() == KEYS.size() && seen == std::set<Key3>(KEYS.begin(), KEYS.end()), "incomplete matched triple list");
    }
    js::Value checks = js::Value::array();
    std::vector<js::Value> check_list;
    for (const js::Value& row : rows.arr) {
        Key3 key = key3_of(row.at("key"), "nonintegral type index");
        Q gain = fr_of(row.at("joint_gain"));
        const std::array<Q, 3>* fk = have_shares ? &factors.at(key) : nullptr;
        js::Value proved;
        if (row.get("coverage")) {
            std::vector<Case> cases;
            if (key == CONTACT_KEY && radial_contact) {
                js::Value drops;
                cases = build_contact(*loaded, floors, fk, drops);
                require_v(js::equal(drops, record.at("contact_drops")), "contact box drops did not reproduce");
            } else {
                check_symmetry(*loaded, key);
                cases = build_cases(*loaded, floors, key, fk);
            }
            proved = prove(*loaded, floors, key, tables, gain, cases, nullptr, fk);
        } else {
            proved = prove_all_edges(*loaded, floors, key, tables, gain);
        }
        require_v(js::equal(proved, row), "a saved triple proof did not reproduce");
        checks.push(proved);
        check_list.push_back(proved);
    }
    Q prefix_gain = total(checks);
    Assembly refined = assemble(inputs, &uniform, nullptr, prefix_gain, true);
    std::vector<std::string> interval = decimal_bracket(density(refined.L), 24);
    Arb improvement = density(incumbent) - density(refined.L);
    require_v(improvement > os::arb_from_fr(GATE) && js::equal(record.at("assembly"), encoded_assembly(refined)) &&
                  js::equal(record.at("prefix_gain"), js::Value::str(prefix_gain.str())) && js::equal(record.at("interval"), dbracket_json(interval)),
              "reassembly disagrees or does not improve the incumbent");
    std::string strict = decimal_bracket(density(refined.L), 15)[1];
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("PASS"));
    out.set("scope", js::Value::str("all packings in R^4"));
    out.set("proof", js::Value::str(relative_to(util::resolve(final_path), residual_dir())));
    out.set("L", jq(refined.L));
    js::Value winner = js::Value::array();
    winner.push(js::Value::str(refined.winner.first));
    winner.push(js::Value::str(refined.winner.second));
    out.set("winner", winner);
    auto argmax = [](const std::vector<Q>& v) {
        size_t best = 0;
        for (size_t i = 1; i < v.size(); i++)
            if (v[i] > v[best]) best = i;
        return (long long)best;
    };
    out.set("a27", jint(argmax(refined.counts_27)));
    out.set("a26", jint(argmax(refined.prefix_25)));
    out.set("checks", checks);
    out.set("interval", dbracket_json(interval));
    out.set("strict_bound_15dp", js::Value::str(strict));
    out.set("prior_interval", dbracket_json(decimal_bracket(density(incumbent), 24)));
    out.set("gain_arb", js::Value::str(improvement.str()));
    // correlate.save(output, ...) with HERE bound to the stage output folder: the folder is the parent of the file
    save_result(util::parent(output_file), util::basename(output_file), out);
    (void)P;
}

// ---------------------------------------------------------------- restricted_slabs: check_marked, proof_for, sum_credit, replay
js::Value check_marked(Prepared& prepared, const Tables& tables, const Key3& key, const Q& base, const Q& bonus, const std::vector<Case>& cases,
                       const std::array<Q, 3>& factors) {
    Model& model = *prepared.model;
    require_v((key == NEAR_KEY || key == MIXED_KEY) && Q(0) < bonus && bonus < Q(1, 100000), "bad marked trial");
    std::vector<FailedBox> failed;
    js::Value record = js::Value::object();
    record.set("key", jkey(key));
    record.set("bonus", jq(bonus));
    record.set("base_floor", jq(base));
    js::Value proof;
    try {
        proof = prove(model, prepared.floors, key, tables, base + bonus, cases, &failed, &factors);
    } catch (const typed::Reject& error) {
        js::Value r = record;
        r.set("status", js::Value::str("UNRESOLVED"));
        r.set("reason", js::Value::str(error.what()));
        r.set("failed_boxes", failed_json(failed));
        return r;
    }
    const size_t expected_corners = key == NEAR_KEY ? 45 : 34;
    const long expected_population = key == NEAR_KEY ? comb_long(22, 3) : 3 * comb_long(22, 2);
    require_v(proof.at("coverage").size() == expected_corners && proof.at("multiplicity").as_i64() == expected_population, "incomplete restricted coverage");
    js::Value domains = js::Value::array();
    for (const Case& c : cases) {
        js::Value d = js::Value::object();
        d.set("domain", jdomain(c.domain));
        d.set("retained_edges", jlist(c.kept));
        d.set("corners", jint((long long)c.corners.corners.size()));
        domains.push(d);
    }
    js::Value r = record;
    r.set("status", js::Value::str("PASS"));
    r.set("domains", domains);
    r.set("proof", proof);
    return r;
}

js::Value proof_for(Prepared& prepared, const Tables& tables, const Key3& key, const Q& bonus) {
    const std::vector<Case>& cases = key == NEAR_KEY ? prepared.near_cases : prepared.mixed_cases;
    return check_marked(prepared, tables, key, prepared.base.at(key), bonus, cases, prepared.weights.at(key));
}

Q sum_credit(const Prepared& prepared, const std::vector<js::Value>& rows) {
    std::set<Key3> keys;
    Q credit(0);
    for (const js::Value& row : rows) {
        Key3 key = key3_of(row.at("key"), "unproved, nonintegral or double-counted marked credit");
        require_v(prepared.counts.count(key) && !keys.count(key) && eq_str(row.at("status"), "PASS"), "unproved, nonintegral or double-counted marked credit");
        keys.insert(key);
        require_v(row.at("bonus").is_str() && row.at("base_floor").is_str() && row.at("proof").at("joint_gain").is_str(), "marked proof requires exact rational values");
        Q bonus = fr_of(row.at("bonus"));
        require_v(bonus > Q(0) && fr_of(row.at("base_floor")) == prepared.base.at(key) && fr_of(row.at("proof").at("joint_gain")) == prepared.base.at(key) + bonus,
                  "marked bonus was not checked");
        credit += Q(prepared.counts.at(key)) * bonus;
    }
    return credit;
}

// fixed_passage.passage(state, credit, verify=True)
js::Value fixed_passage(const Sealed& state, const Q& credit) {
    require_v(Q(0) <= credit && credit <= Q(1, 1000), "invalid or out-of-scope prefix credit");
    Assembly result = sealed_assemble(state.inputs, state.uniform, state.base_credit + credit, true);
    const Q& level = result.L;
    bool ok = result.cut == CUT && result.counts_27.size() == state.base.counts_27.size() && result.counts_27[23] == state.stop && state.stop <= level;
    for (size_t count = 0; ok && count < result.counts_27.size(); count++)
        if (count != 22) ok = ok && result.counts_27[count] == state.base.counts_27[count];
    require_v(ok, "an a=22 credit altered a different M27 count");
    bool prefix_ok = result.prefix_25.size() == state.base.prefix_25.size();
    for (size_t count = 0; prefix_ok && count < result.prefix_25.size(); count++)
        prefix_ok = result.prefix_25[count] == state.base.prefix_25[count] - (count == 22 ? credit : Q(0));
    require_v(prefix_ok, "prefix credit changed a different count or was charged twice");
    bool unrelated = true;
    for (const Group& g : state.base.branches) {
        if (g.name == "M=25" || g.name == "M=26" || g.name == "M=27") continue;
        const Group* found = nullptr;
        for (const Group& h : result.branches)
            if (h.name == g.name) found = &h;
        if (!found) throw py::KeyError(g.name);
        bool same = found->rows.size() == g.rows.size();
        for (size_t i = 0; same && i < g.rows.size(); i++) {
            const Row* other = nullptr;
            for (const Row& r : found->rows)
                if (r.name == g.rows[i].name) other = &r;
            same = other && other->value == g.rows[i].value;
        }
        unrelated = unrelated && same;
    }
    require_v(unrelated, "an unrelated global branch changed");
    Q m27 = branch_at(result.branches, "M=27", "coupled compact prefix");
    Q max27 = result.counts_27[0];
    for (const Q& v : result.counts_27)
        if (v > max27) max27 = v;
    Q all_max = result.branches[0].rows[0].value;
    for (const Group& g : result.branches)
        for (const Row& r : g.rows)
            if (r.value > all_max) all_max = r.value;
    require_v(m27 == max27 && level == all_max, "misassembled global maximum");
    Arb before = density(fr_of(state.incumbent.at("global").at("L"))), after = density(level);
    Arb gain = before - after;
    js::Value r = js::Value::object();
    r.set("assembly", encoded_assembly(result));
    r.set("prefix_credit", jq(credit));
    r.set("incumbent_interval", state.incumbent.at("global").at("interval"));
    r.set("interval", dbracket_json(decimal_bracket(after, 24)));
    r.set("gain_interval", dbracket_json(decimal_bracket(gain, 24)));
    r.set("strict_bound_15dp", js::Value::str(decimal_bracket(after, 15)[1]));
    r.set("beats_safeguard", js::Value::boolean(gain > os::arb_from_fr(GATE)));
    r.set("unchanged_a23_cap", jq(state.stop));
    r.set("unchanged_a23_density", dbracket_json(decimal_bracket(density(state.stop), 24)));
    r.set("at_a23_limit", js::Value::boolean(level == state.stop));
    return r;
}

// restricted_slabs.replay(output, SLABS / "stage-1/result.json"): the output is a folder
void replay_5653(const std::string& output) {
    const std::string res = residual_dir();
    const std::string prior = pjoin(res, "slabs-5653/stage-1/result.json");
    js::Value saved = checked("slabs-5653/stage-1");
    require_v(eq_str(saved.at("status"), "LOCAL PASS") && eq_true(saved.at("global").at("beats_safeguard")), "no exact improvement to replay");
    replay_5555(util::join(output, "old-replay.json"), pjoin(res, "selection-1/result.json"));
    require_v(read_file_exact(util::join(output, "old-replay.json")) == read_file_exact(pjoin(res, "review-1/result.json")), "full baseline replay changed");
    js::Value old = checked("selection-1");
    Sealed state = context_at_cut(old);
    std::unique_ptr<Prepared> prepared = prepare(old);
    (void)prior;
    const js::Value& slabs = saved.at("slabs");
    Tables tables = overlay(prepared->tables, load_extras(*prepared->model, prepared->floors, slabs, true, old_config((long)slabs.size())));
    std::vector<js::Value> prove_rows;
    js::Value prove_json = js::Value::array();
    for (const js::Value& row : saved.at("selected").arr) {
        Key3 key = key3_of(row.at("key"), "wrong marked type or inexact bonus in checkpoint");
        require_v((key == NEAR_KEY || key == MIXED_KEY) && row.at("bonus").is_str(), "wrong marked type or inexact bonus in checkpoint");
        js::Value proof = proof_for(*prepared, key == NEAR_KEY ? tables : prepared->tables, key, fr_of(row.at("bonus")));
        require_v(js::equal(proof, row), "marked coverage changed on full replay");
        prove_rows.push_back(proof);
        prove_json.push(proof);
    }
    std::vector<js::Value> near_rows;
    for (const js::Value& row : prove_rows)
        if (key3_of(row.at("key")) == NEAR_KEY) near_rows.push_back(row);
    js::Value near_only = fixed_passage(state, sum_credit(*prepared, near_rows));
    js::Value result = fixed_passage(state, sum_credit(*prepared, prove_rows));
    js::Value report = js::Value::object();
    report.set("incidence", prepared->census);
    report.set("qualified_001_at_least", jint(prepared->counts.at(MIXED_KEY)));
    report.set("slabs", slabs);
    report.set("selected", prove_json);
    report.set("000_only", near_only);
    report.set("global", result);
    bool same = true;
    for (size_t i = 0; i < report.keys.size(); i++) {
        const js::Value* want = saved.get(report.keys[i]);
        if (!want) throw py::KeyError(report.keys[i]);
        same = same && js::equal(report.vals[i], *want);
    }
    require_v(same && eq_true(result.at("beats_safeguard")), "full mixed reassembly did not reproduce a strict improvement");
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("PASS"));
    for (size_t i = 0; i < report.keys.size(); i++) out.set(report.keys[i], report.vals[i]);
    save_result(output, "result.json", out);
}

// ---------------------------------------------------------------- uniform_23.py, refine.lower_credit, verify_margins.check_target, coupled_stage.marked_credit
using KindKey = std::pair<std::string, std::vector<int>>;

Q lower_credit(const js::Value& row, const std::string& old_dir) {
    if (eq_str(row.at("kind"), "triple")) return Q(0);
    js::Value stats = read_relocated(pjoin(old_dir, "families/G25w_a" + std::to_string(row.at("count").as_i64()) + ".verified.json")).at("checks");
    std::string key;
    const js::Value& k = row.at("key");
    for (size_t i = 0; i < k.arr.size(); i++) key += (i ? "," : "") + std::to_string(k.arr[i].as_i64());
    return saved_pair_floor(stats.at(key), true);
}

struct Witness23 {
    js::Value row;     // the saved witness row with "inherited" added
    KindKey id;
    Q inherited, margin_upper;
    long multiplicity = 0;
};

std::vector<Witness23> witnesses_23(const Joint& joint, Model& loaded) {
    Context ctx = baseline_context();
    require_v(ctx.typed.count(23) && ctx.typed.at(23).source == 23 && ctx.inputs.prefix.at(23) == joint.inputs.prefix.at(23), "wrong inherited a=23 prefix");
    js::Value old = read_relocated(pjoin(pjoin(pjoin(paths().schur, "margin-5524"), "SHARP_WITNESSES.json"), ""));
    require_v(eq_str(old.at("status"), "PASS"), "missing prior exact witness bank");
    std::vector<js::Value> saved;
    for (const js::Value& row : old.at("witnesses").arr)
        if (eq_int(row.at("count"), 23)) saved.push_back(row);
    std::set<KindKey> expected = {{"pair", {0, 0}}, {"pair", {0, 1}}, {"pair", {1, 1}}, {"triple", {0, 0, 0}}, {"triple", {0, 0, 1}}, {"triple", {0, 1, 1}}};
    std::set<KindKey> got;
    for (const js::Value& row : saved) {
        std::vector<int> key;
        for (const js::Value& v : row.at("key").arr) key.push_back((int)v.as_i64());
        got.insert({row.at("kind").as_str(), key});
    }
    require_v(saved.size() == expected.size() && got == expected, "incomplete a=23 witness bank");
    std::vector<Witness23> out;
    for (const js::Value& row : saved) {
        bool ok = row.at("count").is_int() && row.at("point").size() == 3;
        for (const js::Value& v : row.at("point").arr) ok = ok && v.is_str();
        for (const js::Value& v : row.at("key").arr) ok = ok && v.is_int();
        require_v(ok, "inexact witness");
        Witness23 w;
        w.row = row;
        std::vector<int> key;
        for (const js::Value& v : row.at("key").arr) key.push_back((int)v.as_i64());
        w.id = {row.at("kind").as_str(), key};
        Pt3 point = {fr_of(row.at("point").arr[0]), fr_of(row.at("point").arr[1]), fr_of(row.at("point").arr[2])};
        Q upper;
        long multiplicity;
        if (w.id.first == "pair") {
            Key2 k2 = {key[0], key[1]};
            upper = d4s::endpoint(pair_value(loaded, k2, point), true);
            multiplicity = typed::pair_count({23, 2}, k2[0], k2[1]);
        } else {
            Key3 k3 = {key[0], key[1], key[2]};
            upper = d4s::endpoint(triple_value(loaded, k3, point), true);
            multiplicity = typed::triple_count({23, 2}, k3[0], k3[1], k3[2]);
        }
        require_v(upper == fr_of(row.at("margin_upper")) && eq_int(row.at("multiplicity"), multiplicity), "a=23 witness did not re-evaluate");
        w.inherited = lower_credit(row, ctx.old_dir);
        w.margin_upper = fr_of(row.at("margin_upper"));
        w.multiplicity = multiplicity;
        require_v(Q(0) <= w.inherited && w.inherited < w.margin_upper, "witness incompatible with inherited floor");
        out.push_back(w);
    }
    return out;
}

// returns the uniform credit; floors by (kind, key)
Q counts_and_credit(const std::vector<js::Value>& proofs, const std::vector<Witness23>& witness, std::map<KindKey, Q>& floors) {
    std::map<KindKey, const Witness23*> book;
    for (const Witness23& w : witness) {
        book[w.id] = &w;
        floors[w.id] = w.inherited;
    }
    std::set<KindKey> used;
    Q result(0);
    for (const js::Value& proof : proofs) {
        std::string kind = proof.at("kind").as_str();
        KindKey id{kind, key_text(proof.at("key").as_str())};
        bool ok = book.count(id) && !used.count(id) && eq_str(proof.at("status"), "PASS") && proof.at("count").is_int() && eq_int(proof.at("count"), 23);
        const js::Value* marked = proof.get("marked");
        ok = ok && (!marked || (marked->is_bool() && !marked->b)) && proof.at("requested").is_str() && proof.at("total_floor").is_str();
        require_v(ok, "wrong or duplicate uniform proof");
        used.insert(id);
        const Witness23& row = *book.at(id);
        Q total = fr_of(proof.at("total_floor"));
        require_v(row.inherited < fr_of(proof.at("requested")) && fr_of(proof.at("requested")) <= total && total <= row.margin_upper, "uniform floor not in exact bracket");
        long count = kind == "pair" ? typed::pair_count({23, 2}, id.second[0], id.second[1]) : typed::triple_count({23, 2}, id.second[0], id.second[1], id.second[2]);
        require_v(count == row.multiplicity, "incorrect a=23 multiplicity");
        floors[id] = total;
        result += Q(count) * (total - row.inherited);
    }
    require_v(!used.empty(), "no new uniform proof");
    return result;
}

js::Value triple_floor(Model& loaded, const Key3& key, const Q& aim, bool marked) {
    Domain domain = triple_domain(loaded, key);
    if (marked) domain[0].first = Q(0);
    Q threshold = loaded.triple_old(key) - aim;
    exact::Tensor3 tensor = loaded.ec().R_tensor(key);
    std::vector<double> coeffs = root_tensor_up(tensor, domain);
    double upper = typed::float_down(threshold);
    tcheck::OnBox on_box = [upper](const std::vector<double>&, const std::vector<double>&, size_t n) { return std::vector<double>(n, upper); };
    long boxes = run_t_checker(coeffs, (size_t)tensor.n, domain, upper, on_box, 450000, nullptr);
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("kind", js::Value::str("triple"));
    r.set("count", jint(23));
    r.set("key", js::Value::str(key_join(key)));
    r.set("requested", jq(aim));
    r.set("checked_threshold", jq(threshold));
    r.set("total_floor", jq(aim));
    js::Value cov = js::Value::object();
    cov.set("boxes", jint(boxes));
    r.set("coverage", cov);
    r.set("marked", js::Value::boolean(marked));
    return r;
}

// verify_margins.check_target, pair branch (the triple branch, prove_triple, is not executed by step 26)
js::Value check_target_pair(Model& model, int count, const Key2& key, const Q& margin) {
    Q threshold = model.pair_old(key) + margin;
    d4::typed::PairResult pr = typed::pair_check(model.ec(), model.L.AR, model.ks, model.q(), model.L.lam, model.M(), key, threshold, 450000, 105);
    js::Value coverage = js::Value::object();
    coverage.set("boxes", jint(pr.boxes));
    coverage.set("closed", jint(pr.closed));
    coverage.set("grad_closed", jint(pr.grad_closed));
    coverage.set("dropped", jint(pr.dropped));
    coverage.set("arb_calls", jint(pr.arb_calls));
    coverage.set("worst_margin", js::Value::real(pr.worst_margin));
    Q credit = margin + saved_pair_floor(coverage, true);
    js::Value r = js::Value::object();
    r.set("status", js::Value::str("PASS"));
    r.set("kind", js::Value::str("pair"));
    r.set("count", jint(count));
    r.set("key", js::Value::str(key_join2(key)));
    r.set("requested", jq(margin));
    r.set("checked_threshold", jq(threshold));
    r.set("total_floor", jq(credit));
    r.set("coverage", coverage);
    return r;
}

js::Value replay_uniform(Model& loaded, const js::Value& proof) {
    std::vector<int> key = key_text(proof.at("key").as_str());
    Q aim = fr_of(proof.at("requested"));
    if (eq_str(proof.at("kind"), "pair")) return check_target_pair(loaded, 23, {key.at(0), key.at(1)}, aim);
    return triple_floor(loaded, {key.at(0), key.at(1), key.at(2)}, aim, false);
}

Q marked_credit(const std::vector<js::Value>& proofs, const std::map<KindKey, Q>& floors, const js::Value& census) {
    std::map<KindKey, long> counts = {{{"triple", {0, 0, 0}}, census.at("qualified_000_at_least").as_i64()},
                                      {{"triple", {0, 0, 1}}, census.at("qualified_001_at_least").as_i64()},
                                      {{"pair", {0, 0}}, census.at("qualified_001_at_least").as_i64() / 2}};
    Q result(0);
    std::set<KindKey> used;
    for (const js::Value& row : proofs) {
        std::string kind = row.at("kind").as_str();
        std::vector<int> key;
        if (kind == "pair") {
            for (const js::Value& v : row.at("key").arr) {
                if (!v.is_int()) throw py::ValueError("wrong marked pair floor");
                key.push_back((int)v.as_i64());
            }
        } else {
            key = key_text(row.at("key").as_str());
        }
        KindKey id{kind, key};
        require_v(eq_str(row.at("status"), "PASS") && counts.count(id) && !used.count(id), "unproved or duplicate marked credit");
        Q increment;
        if (kind == "pair") {
            auto it = floors.find(id);
            if (it == floors.end()) throw py::KeyError("floor");
            require_v(fr_of(row.at("base")) == it->second, "wrong marked pair floor");
            increment = fr_of(row.at("increment"));
        } else {
            require_v(eq_true(row.at("marked")) && eq_int(row.at("count"), 23), "unmarked or other-count triple");
            auto it = floors.find(id);
            if (it == floors.end()) throw py::KeyError("floor");
            increment = fr_of(row.at("total_floor")) - it->second;
        }
        require_v(increment > Q(0), "no incremental marked credit");
        used.insert(id);
        result += Q(counts.at(id)) * increment;
    }
    return result;
}

// ---------------------------------------------------------------- fund_joint.prove_mixed
js::Value prove_mixed(Prepared& prepared, const Tables& tables, const std::vector<Case>& cases, const Q& bonus) {
    Model& model = *prepared.model;
    require_v(Q(0) < bonus && bonus < Q(1, 100000), "bad joint 001 bonus");
    std::vector<FailedBox> failed;
    js::Value data = js::Value::object();
    data.set("key", jkey(MIXED_KEY));
    data.set("bonus", jq(bonus));
    data.set("base_floor", jq(prepared.base.at(MIXED_KEY)));
    js::Value proof;
    try {
        proof = prove(model, prepared.floors, MIXED_KEY, tables, prepared.base.at(MIXED_KEY) + bonus, cases, &failed, &prepared.weights.at(MIXED_KEY));
    } catch (const typed::Reject& error) {
        // Python builds the UNRESOLVED record with a legal witness (witness_upper); the saved row can never equal it, so the
        // caller rejects either way. The witness is not computed here.
        throw py::ValueError(std::string("a22 stronger marked proof changed (joint 001 target not proved: ") + error.what() + ")");
    }
    size_t terms = 0;
    for (const Case& c : cases) terms += c.corners.corners.size();
    require_v(proof.at("coverage").size() == terms && proof.at("multiplicity").as_i64() == 693, "incomplete upgraded 001 proof");
    js::Value r = data;
    r.set("status", js::Value::str("PASS"));
    r.set("proof", proof);
    return r;
}

// ---------------------------------------------------------------- replay_joint
std::pair<Q, js::Value> verify23(const Joint& joint, const js::Value& source) {
    std::unique_ptr<Model> model = load_model(23);
    js::Value census = incidence_23();
    std::vector<Witness23> witness = witnesses_23(joint, *model);
    std::vector<js::Value> regular;
    js::Value regular_json = js::Value::array();
    for (const js::Value& row : source.at("uniform").arr) {
        js::Value r = replay_uniform(*model, row);
        regular.push_back(r);
        regular_json.push(r);
    }
    require_v(js::equal(regular_json, source.at("uniform")) && regular.size() == 6, "a23 uniform proof changed");
    std::map<KindKey, Q> floors;
    Q uniform = counts_and_credit(regular, witness, floors);
    check_symmetry(*model, NEAR_KEY);
    std::vector<js::Value> marked;
    js::Value marked_json = js::Value::array();
    for (const js::Value& row : source.at("marked").arr) {
        bool kind_ok = eq_str(row.at("kind"), "pair") || eq_str(row.at("kind"), "triple");
        require_v(eq_str(row.at("status"), "PASS") && kind_ok, "bad a23 marked proof");
        if (eq_str(row.at("kind"), "pair")) {
            Key2 key = key2_of(row.at("key"), "wrong a23 marked P domain");
            const js::Value& band = row.at("band");
            bool ok = key == Key2{0, 0} && band.is_array() && band.size() == 2 && fr_of(band.arr[0]) == Q(0) &&
                      fr_of(band.arr[1]) == triple_domain(*model, NEAR_KEY)[0].second;
            require_v(ok, "wrong a23 marked P domain");
            Q begin = fr_of(row.at("base")), increase = fr_of(row.at("increment"));
            js::Value proof = prove_pair_band(*model, key, fr_of(band.arr[0]), fr_of(band.arr[1]), begin + increase, 96000);
            require_v(js::equal(proof, row.at("coverage")), "a23 marked pair proof changed");
            marked.push_back(row);
            marked_json.push(row);
        } else {
            std::vector<int> kt = key_text(row.at("key").as_str());
            Key3 key = {kt.at(0), kt.at(1), kt.at(2)};
            require_v(kt.size() == 3 && (key == NEAR_KEY || key == MIXED_KEY) && eq_true(row.at("marked")) && row.at("count").is_int() && eq_int(row.at("count"), 23),
                      "wrong a23 marked T domain");
            js::Value proof = triple_floor(*model, key, fr_of(row.at("total_floor")), true);
            require_v(js::equal(proof, row), "a23 marked triple proof changed");
            marked.push_back(proof);
            marked_json.push(proof);
        }
    }
    Q total_credit = uniform + marked_credit(marked, floors, census);
    require_v(js::equal(census, source.at("incidence")) && total_credit == fr_of(source.at("reconcile").at("global").at("credit23")), "a23 credit changed");
    js::Value out = js::Value::object();
    out.set("incidence", census);
    out.set("uniform", regular_json);
    out.set("marked", marked_json);
    out.set("credit23", jq(total_credit));
    return {total_credit, out};
}

std::pair<Q, js::Value> verify22(const Joint& joint, const js::Value& selected) {
    std::unique_ptr<Prepared> prepared = prepare(joint.old);
    Tables tables = tables22(joint, *prepared, selected.at("near_slabs"), selected.at("mixed_slabs"), true);
    const js::Value& mode = selected.at("a22_mode");
    require_v(eq_str(mode, "contact") || eq_str(mode, "contact-refined") || eq_str(mode, "original"), "invalid a22 001 mode");
    std::vector<Case> cases;
    const js::Value& drop_proof = selected.at("drop_proof");
    const bool has_drops = drop_proof.is_array() ? drop_proof.size() > 0 : !drop_proof.is_null();
    if (has_drops) {
        js::Value drops;
        cases = contact_cases(*prepared->model, prepared->floors, prepared->weights.at(MIXED_KEY), drops, eq_str(mode, "contact-refined"));
        require_v(js::equal(drops, drop_proof), "a22 contact cuts changed");
    } else {
        require_v(eq_str(mode, "original"), "missing a22 contact cuts");
    }
    std::vector<js::Value> verified;
    js::Value verified_json = js::Value::array();
    for (const js::Value& row : selected.at("a22_proofs").arr) {
        Key3 key = key3_of(row.at("key"), "invalid a22 marked proof");
        Q bonus = fr_of(row.at("bonus"));
        require_v(key == NEAR_KEY || key == MIXED_KEY, "invalid a22 marked proof");
        js::Value proof;
        if (!eq_str(mode, "original") && key == MIXED_KEY) proof = prove_mixed(*prepared, tables, cases, bonus);
        else proof = proof_for(*prepared, key == NEAR_KEY ? tables : prepared->tables, key, bonus);
        require_v(js::equal(proof, row), "a22 stronger marked proof changed");
        verified.push_back(proof);
        verified_json.push(proof);
    }
    return {credit_22(joint, *prepared, verified), verified_json};
}

}  // namespace

std::string residuals_run(const std::string& output) {
    const std::string res = residual_dir();
    js::Value selected = checked("joint-5669/contact-next-1");
    require_v(eq_str(selected.at("status"), "LOCAL PASS") && eq_str(selected.at("a23_source"), "coupled-1/result.json") && eq_true(selected.at("global").at("beats_safeguard")),
              "no strict verified candidate to replay");
    js::Value source = checked("joint-5669/coupled-1");
    require_v(eq_str(source.at("status"), "LOCAL PASS"), "invalid guarded source");
    Joint joint;
    const std::string baseline = util::join(output, "baseline");
    util::mkdir_new(baseline);
    replay_5653(baseline);
    require_v(read_file_exact(util::join(baseline, "result.json")) == read_file_exact(pjoin(res, "slabs-5653/replay-1/result.json")), "old full replay changed");
    auto r23 = verify23(joint, source);
    auto r22 = verify22(joint, selected);
    Evaluation final = joint.evaluate(r22.first, r23.first);
    js::Value final_json = evaluation_json(final);
    require_v(js::equal(final_json, selected.at("global")) && final.beats_safeguard, "full joint result did not reproduce");
    js::Value out = js::Value::object();
    out.set("status", js::Value::str("PASS"));
    out.set("a23", r23.second);
    out.set("a22", r22.second);
    out.set("global", final_json);
    save_result(output, "result.json", out);
    return "D4 JOINT FULL REPLAY: PASS < " + final.strict_15dp;
}


Credit23 uniform_credit23(const Joint& joint, Model& loaded, const js::Value& uniform_rows) {
    std::vector<Witness23> witness = witnesses_23(joint, loaded);
    std::vector<js::Value> rows(uniform_rows.arr.begin(), uniform_rows.arr.end());
    Credit23 c;
    c.uniform = counts_and_credit(rows, witness, c.floors);
    return c;
}

Q marked_credit23(const js::Value& marked_rows, const Credit23& credit, const js::Value& census) {
    std::vector<js::Value> rows(marked_rows.arr.begin(), marked_rows.arr.end());
    return marked_credit(rows, credit.floors, census);
}

std::pair<Q, js::Value> verify23_public(const Joint& joint, const js::Value& source) { return verify23(joint, source); }

}  // namespace d4s
