// Port of schur/residual-5555/sign-5746/rank_joint.py (marked_counts, price, run); degree_profile and independence_wedges are in
// price_base.cpp.
#include "rank_joint.hpp"

#include <algorithm>

#include "order_stat.hpp"
#include "pyerr.hpp"
#include "shared00.hpp"
#include "util.hpp"

namespace d4s::price {

namespace {
bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }
long comb(long n, long k) { return comb_long(n, k); }

js::Value census_with(const js::Value& census, long qualified_001) {
    js::Value out = census;
    out.set("qualified_001_at_least", js::Value::integer(qualified_001));
    return out;
}
js::Value census_pair(long q001, long q000) {
    js::Value out = js::Value::object();
    out.set("qualified_001_at_least", js::Value::integer(q001));
    out.set("qualified_000_at_least", js::Value::integer(q000));
    return out;
}
js::Value profile_json(const DegreeProfile& p) {
    // result of degree_profile: floors by size only (the by_edges profile is not part of any report)
    js::Value o = js::Value::object();
    for (const auto& kv : p.floors) o.set(std::to_string(kv.first), js::Value::integer(kv.second));
    return o;
}
}  // namespace

js::Value marked_counts(const EdgeBound& bound, const js::Value& census, const Q& edge_weight, const Q& triple_weight, const DegreeProfile* profile) {
    const long size = bound.population;
    const long edge_floor = census.at("qualified_001_at_least").as_i64() / 2, ones_floor = census.at("qualified_000_at_least").as_i64();
    require_v(size == 23 && edge_weight > Q(0) && triple_weight > Q(0), "invalid 23-near marked count weights");
    Q cut = bound.negative_projection_cut;
    EdgeBound smaller = edge_bound(size - 1, 4, bound.cosine_upper, &cut, true);
    sign::TriangleTable table(size);
    bool have = false;
    Q best_score;
    long best_edges = 0, best_wedges = 0, best_triangles = 0, best_ones = 0;
    long slots = 0, stop = comb(size, 2) + 1;
    for (long edges = bound.edge_floor; edges < stop; edges++) {
        Q edge_credit = Q(edges - edge_floor) * edge_weight;
        if (have && edge_credit >= best_score) {
            stop = edges;
            break;
        }
        const long cap = std::min(size - 1, edges - smaller.edge_floor);
        const long wedge_stop = profile ? profile->by_edges.at(edges).second : edges * (cap - 1);
        const long wedges_start = sign::balanced(2 * edges, size, 2);
        for (long wedges = wedges_start; wedges <= wedge_stop; wedges++) {
            slots++;
            std::optional<long> triangles = table.triangle_floor(edges, wedges, 0, cap);
            if (!triangles) continue;
            const long ones = std::max(ones_floor, (size - 2) * edges - wedges + *triangles);
            if (ones > comb(size, 3)) continue;
            Q score = edge_credit + Q(ones - ones_floor) * triple_weight;
            bool better = !have;
            if (have) {
                if (score != best_score) better = score < best_score;
                else if (edges != best_edges) better = edges < best_edges;
                else if (wedges != best_wedges) better = wedges < best_wedges;
                else if (*triangles != best_triangles) better = *triangles < best_triangles;
                else better = ones < best_ones;
            }
            if (better) {
                have = true;
                best_score = score;
                best_edges = edges;
                best_wedges = wedges;
                best_triangles = *triangles;
                best_ones = ones;
            }
        }
    }
    require_v(have && slots > 0 && best_score > Q(bound.edge_floor - edge_floor) * edge_weight, "vertex deletion did not raise the 23-near marked credit");
    js::Value r = js::Value::object();
    r.set("added23", jq(best_score));
    r.set("minimizing_relaxed_row", jlist({(int)best_edges, (int)best_wedges, (int)best_triangles, (int)best_ones}));
    r.set("visited_rows", jint(slots));
    r.set("edge_cutoff_by_dominance", jint(stop));
    r.set("one_deleted_bound", smaller.json);
    r.set("edge_weight", jq(edge_weight));
    r.set("triple_weight", jq(triple_weight));
    return r;
}

namespace {
js::Value price_23(const Joint& joint, const js::Value& old, bool verify, bool envelope, bool degree_price, bool profile_price, bool independence) {
    Existing ex = existing();
    const js::Value& source = ex.author.at("a23");
    js::Value census = incidence_23();
    require_v(js::equal(source.at("incidence"), census) && js::equal(old.at("credit23"), source.at("credit23")), "different paid a23 tally");
    if (verify) {
        js::Value coupled = checked("joint-5669/coupled-1");
        auto refreshed = verify23_public(joint, coupled);
        require_v(js::equal(refreshed.second, source), "original a23 proof changed");
    }
    std::unique_ptr<Model> loaded = load_model(23);
    Model& model = *loaded;
    require_v(model.M() == 25 && model.lo(0) == Q(2) && Q(4) + model.lo(0) * model.lo(0) > model.hi(0) * model.hi(0), "wrong 23-near contact domain");
    Q cut(envelope ? 737 : 869, 1000);
    EdgeBound bound = edge_bound(23, 4, d4::typed::tau(model.hi(0), model.hi(0)), &cut, envelope);
    require_v(bound.edge_floor == (envelope ? 69 : 62) && source.at("marked").size() == 3, "unexpected 23-near signed rank data");
    Credit23 credit = uniform_credit23(joint, model, source.at("uniform"));
    Q old_marked = marked_credit23(source.at("marked"), credit, census);
    require_v(credit.uniform + old_marked == fr_of(old.at("credit23")), "old 23-near accounting did not reproduce");
    js::Value updated = census_with(census, 2 * bound.edge_floor);
    Q new_marked = marked_credit23(source.at("marked"), credit, updated);
    require_v(old_marked < new_marked, "no additional 23-near credit");
    js::Value report = js::Value::object();
    report.set("rank_bound", bound.json);
    report.set("original_incidence", census);
    report.set("updated_incidence", updated);
    report.set("old_marked_credit", jq(old_marked));
    report.set("new_marked_credit", jq(new_marked));
    Q added23 = new_marked - old_marked;
    report.set("added23", jq(added23));
    if (degree_price) {
        Q edge_weight = marked_credit23(source.at("marked"), credit, census_pair(2, 0));
        Q triple_weight = marked_credit23(source.at("marked"), credit, census_pair(0, 1));
        require_v(added23 == Q(bound.edge_floor - 42) * edge_weight, "different independent edge accounting");
        DegreeProfile profile;
        const DegreeProfile* pp = nullptr;
        if (profile_price) {
            profile = degree_profile(bound, independence);
            pp = &profile;
            report.set("induced_floors_by_size", profile_json(profile));
        }
        js::Value tally = marked_counts(bound, census, edge_weight, triple_weight, pp);
        report.set("degree_tally", tally);
        report.set("added23", tally.at("added23"));
        report.set("new_marked_credit", jq(old_marked + fr_of(tally.at("added23"))));
    }
    return report;
}
}  // namespace

js::Value rank_joint_run(const std::string& output, bool replay, bool envelope, bool degree_price, bool profile_price, bool independence, std::string* line) {
    SignContext context = parent_context();
    Joint& joint = *context.joint;
    js::Value reference = checked("sign-5746/rank-match-1");
    js::Value selected = checked("sign-5746/full-review-2");
    require_v(eq_str(reference.at("status"), "PASS") && eq_str(selected.at("status"), "PASS"), "missing 22-near evidence");
    if (replay) {
        const std::string contact_output = util::join(output, "shared00");
        util::mkdir_new(contact_output);
        shared00_run(contact_output);
        require_v(js::equal(read_relocated(util::join(contact_output, "result.json")), selected), "linked shared contact replay changed");
    }
    const js::Value& old = reference.at("global");
    require_v(js::equal(old.at("assembly").at("L"), old.at("M27_a23")), "23-near branch not active");
    js::Value layers = js::Value::array();
    layers.push(context.parent.at("layers").arr.at(0));
    layers.push(selected.at("layer"));
    EdgeBound bound22 = checked_bound(*context.prepared, true, envelope);
    DegreeProfile profile22;
    const DegreeProfile* p22 = nullptr;
    if (profile_price) {
        profile22 = degree_profile(bound22, independence);
        p22 = &profile22;
    }
    js::Value proof22;
    if (replay || envelope) {
        std::map<long, std::pair<long, long>> prof;
        if (p22) prof = p22->by_edges;
        proof22 = sign_passage(context, layers, false, bound22.edge_floor, p22 ? &prof : nullptr);
    } else {
        proof22 = reference;
    }
    if (!envelope) {
        bool same = js::equal(bound22.json, reference.at("rank_bound"));
        for (size_t i = 0; i < proof22.keys.size(); i++) {
            const js::Value* want = reference.get(proof22.keys[i]);
            same = same && want && js::equal(proof22.vals[i], *want);
        }
        require_v(same, "22-near tally changed");
    }
    js::Value count = price_23(joint, old, replay, envelope, degree_price, profile_price, independence);
    const js::Value& prior22 = proof22.at("global");
    Evaluation result = joint.evaluate(fr_of(prior22.at("credit22")), fr_of(old.at("credit23")) + fr_of(count.at("added23")));
    require_v(result.M27_a22 == fr_of(prior22.at("M27_a22")) && result.M26 == fr_of(prior22.at("M26")) && result.assembly.L < fr_of(old.at("assembly").at("L")),
              "not a strict joint improvement");
    py::Arb prior_density = density(fr_of(old.at("assembly").at("L"))), final_density = density(result.assembly.L);
    py::Arb original_density = density(fr_of(context.parent.at("global").at("assembly").at("L")));
    require_v(prior_density > final_density, "no outward joint gain");
    js::Value report = js::Value::object();
    report.set("global", evaluation_json(result));
    report.set("a23", count);
    report.set("parent_density_interval", context.parent.at("new_density_interval"));
    report.set("prior_density_interval", reference.at("new_density_interval"));
    report.set("new_density_interval", dbracket_json(decimal_bracket(final_density, 30)));
    report.set("gain_vs_5691", dbracket_json(decimal_bracket(original_density - final_density, 30)));
    report.set("gain_vs_22_only", dbracket_json(decimal_bracket(prior_density - final_density, 30)));
    js::Value a22;
    if (envelope) {
        js::Value earlier = checked("sign-5746/rank-joint-1");
        py::Arb gain = density(fr_of(earlier.at("global").at("assembly").at("L"))) - final_density;
        require_v(gain > 0 && fr_of(old.at("credit22")) < fr_of(prior22.at("credit22")), "projection envelope did not improve both caps");
        a22 = js::Value::object();
        a22.set("rank_bound", bound22.json);
        a22.set("tally", proof22.at("tally"));
        report.set("a22", a22);
        report.set("gain_vs_matching", dbracket_json(decimal_bracket(gain, 30)));
    }
    if (degree_price) {
        js::Value earlier = checked("sign-5746/rank-envelope-1");
        py::Arb gain = density(fr_of(earlier.at("global").at("assembly").at("L"))) - final_density;
        require_v(gain > 0, "joint marked counts did not improve the projection estimate");
        report.set("gain_vs_envelope", dbracket_json(decimal_bracket(gain, 30)));
    }
    if (profile_price) {
        js::Value earlier = checked("sign-5746/rank-degree-1");
        py::Arb gain = density(fr_of(earlier.at("global").at("assembly").at("L"))) - final_density;
        require_v(gain > 0 && fr_of(earlier.at("global").at("credit22")) < fr_of(prior22.at("credit22")), "degree profile did not improve both caps");
        report.set("gain_vs_one_deleted", dbracket_json(decimal_bracket(gain, 30)));
        js::Value a = report.at("a22");
        a.set("induced_floors_by_size", profile_json(profile22));
        report.set("a22", a);
    }
    if (independence) {
        js::Value earlier = checked("sign-5746/rank-profile-1");
        py::Arb gain = density(fr_of(earlier.at("global").at("assembly").at("L"))) - final_density;
        require_v(gain > 0 && fr_of(earlier.at("global").at("credit22")) <= fr_of(prior22.at("credit22")), "independence budget gave no joint gain");
        report.set("gain_vs_degree_profile", dbracket_json(decimal_bracket(gain, 30)));
    }
    if (replay) {
        const char* name = independence ? "rank-independence-1" : profile_price ? "rank-profile-1" : degree_price ? "rank-degree-1" : envelope ? "rank-envelope-1" : "rank-joint-1";
        js::Value source = checked(std::string("sign-5746/") + name);
        bool ok = eq_str(source.at("status"), "LOCAL PASS");
        std::vector<std::string> keys;
        for (size_t i = 0; i < source.keys.size(); i++)
            if (source.keys[i] != "status") keys.push_back(source.keys[i]);
        ok = ok && keys.size() == report.keys.size();
        for (size_t i = 0; ok && i < report.keys.size(); i++) {
            const js::Value* want = source.get(report.keys[i]);
            ok = want && js::equal(report.vals[i], *want);
        }
        require_v(ok, "joint replay changed");
    }
    js::Value out = report;
    out.set("status", js::Value::str(replay ? "PASS" : "LOCAL PASS"));
    save_result(output, "result.json", out);
    if (line) *line = std::string("D4 JOINT RANK ") + (replay ? "REPLAY" : "SELECTION") + ": PASS < " + result.strict_15dp;
    return report;
}

}  // namespace d4s::price
