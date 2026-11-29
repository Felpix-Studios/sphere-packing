// Port of schur/residual-5555/incidence-6144/joint-6221/price_joint.py (wedge_cap, next_count_price, initial_prices, use_a23_gap,
// price, run): the top of the replay chain of the graph-anchor stage.
#include <algorithm>

#include "chain.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4s::price {

namespace {
const char* CAPS[3] = {"M26", "M27_a22", "M27_a23"};
const std::array<long, 4> ANCHOR = {61, 352, 11, 879};
const char* SOURCE = "incidence-6144/mixed-coord-replay";

js::Value jlong(long x) { return js::Value::integer(x); }
js::Value dbj(const Arb& x, int digits) { return dbracket_json(decimal_bracket(x, digits)); }
Q gain_q() { return Q(1, 1000000000000000L); }

const Q& cap_value(const Evaluation& e, int index) { return index == 0 ? e.M26 : index == 1 ? e.M27_a22 : e.M27_a23; }

js::Value initial_prices(const js::Value& global_old) {
    Q cap = fr_of(global_old.at("assembly").at("L"));
    std::array<Q, 3> values = {fr_of(global_old.at(CAPS[0])), fr_of(global_old.at(CAPS[1])), fr_of(global_old.at(CAPS[2]))};
    require_v(cap == values[1] && values[1] > values[0] && values[0] > values[2], "wrong uncapped baseline");
    std::array<Arb, 3> brackets = {density(values[0]), density(values[1]), density(values[2])};
    const Arb& best = brackets[1];
    Arb gain = d4::os::arb_from_fr(gain_q());
    Arb needed = (pow(d4::os::PI_ARB(), 2) / 2) * gain / (best * (best - gain));
    js::Value out = js::Value::object();
    for (int i = 0; i < 3; i++) {
        js::Value item = js::Value::object();
        item.set("cap", jq(values[(size_t)i]));
        item.set("density_interval", dbj(brackets[(size_t)i], 47));
        item.set("cap_gap", jq(cap - values[(size_t)i]));
        item.set("density_gap_interval", values[(size_t)i] != cap ? dbj(best - brackets[(size_t)i], 47) : jstrs({"0", "0"}));
        item.set("credit_needed_for_1e_15", dbj(needed - d4::os::arb_from_fr(cap - values[(size_t)i]), 45));
        out.set(CAPS[i], item);
    }
    return out;
}

struct Added23 {
    js::Value json;
    Q added;
};
Added23 use_a23_gap(const js::Value& old, const js::Value& source) {
    Q w0 = fr_of(source.at("degree_tally").at("edge_weight")), w1 = fr_of(source.at("degree_tally").at("triple_weight"));
    const Q scale = qlcm_den(w0, w1);
    const Q edge_cost = qnum(w0) * (scale / qden(w0)), one_cost = qnum(w1) * (scale / qden(w1));
    const Q incumbent = fr_of(old.at("tally").at("credit")) * scale;
    const js::Value& audit = old.at("coverage").at("strict");
    const js::Value& floor_edges_v = source.at("rank_bound").at("edge_floor");
    const js::Value& at_ceiling = old.at("at_frozen_a22_ceiling");
    require_v(scale == Q::parse("10000000000000000000000") && int_eq(floor_edges_v, 69) && incumbent.is_integer() && at_ceiling.is_bool() && at_ceiling.b &&
                  old.at("tally").at("minimizing_relaxed_profile").is_null() && fr_of(old.at("tally").at("price_ceiling")) * scale == incumbent && old.at("coverage").at("equal").is_null() &&
                  js::equal(audit.at("slots"), old.at("tally").at("slots_below_ceiling")) && int_eq(audit.at("slots"), 1582) && audit.at("ties").is_array() && audit.at("ties").arr.empty(),
              "unverified a23 all-slot cutoff");
    auto price = next_count_price((long)floor_edges_v.as_i64(), comb(23, 2), 806, comb(23, 3), edge_cost, one_cost, incumbent);
    require_v(price.has_value() && price->score >= incumbent, "missing exact a23 support");
    Added23 out;
    out.added = price->score / scale - incumbent / scale;
    js::Value j = js::Value::object();
    j.set("scale", js::Value::integer_text(scale.str()));
    j.set("edge_weight", jq(w0));
    j.set("one_edge_triple_weight", jq(w1));
    j.set("old_scaled_price", js::Value::integer_text(incumbent.str()));
    j.set("next_scaled_price", js::Value::integer_text(price->score.str()));
    j.set("next_nominal_counts", jl({price->edges, price->ones}));
    j.set("added", jq(out.added));
    out.json = j;
    return out;
}
}  // namespace

long wedge_cap(long edges, long one_deleted, long two_deleted) {
    require_v(edges == 61 && one_deleted == 54 && two_deleted == 48, "wrong 6221 rank context");
    const long degree = edges - one_deleted;
    require_v(2 * degree > edges - two_deleted, "maximum-degree clique not forced");
    return floor_div(2 * edges * (degree - 2) + degree * (degree + 1), 2);
}

// next_count_price: nullopt for None; scores are exact integers (they exceed 64 bits)
std::optional<CountPrice> next_count_price(long floor_edges, long ceil_edges, long floor_ones, long ceil_ones, const Q& edge_cost, const Q& one_cost, const Q& cutoff) {
    require_v(42 <= floor_edges && floor_edges <= ceil_edges && ceil_edges <= comb(23, 2) && 806 <= floor_ones && floor_ones <= ceil_ones && ceil_ones <= comb(23, 3) &&
                  edge_cost.is_integer() && one_cost.is_integer() && cutoff.is_integer() && std::min(edge_cost, one_cost) > Q(0) && cutoff >= Q(0),
              "invalid count-price domain");
    std::optional<CountPrice> best;
    for (long edges = floor_edges; edges <= ceil_edges; edges++) {
        const Q edge = Q(edges - 42) * edge_cost;
        if (best && edge > best->score) break;
        // ones = max(floor_ones, 806 + (-((edge - cutoff) // one_cost)))
        const Q floored = qfloor_q((edge - cutoff) / one_cost);
        const Q ones_q = std::max(Q(floor_ones), Q(806) - floored);
        if (ones_q <= Q(ceil_ones)) {
            const long ones = (long)ones_q.to_double();
            CountPrice item = {edge + Q(ones - 806) * one_cost, edges, ones};
            if (!best || std::make_tuple(item.score, item.edges, item.ones) < std::make_tuple(best->score, best->edges, best->ones)) best = item;
        }
    }
    return best;
}

namespace {
struct PriceResult {
    js::Value json;
    bool strict_gain = false;
    std::string strict_15dp;
    std::vector<std::string> binding;
    js::Value gain_interval;
};

PriceResult price(const std::string& output) {
    const std::string incidence = pjoin(paths().schur, "residual-5555/incidence-6144");
    js::Value old = checked(SOURCE);
    js::Value author = checked("incidence-6144/mixed-review-1");
    checked("incidence-6144/mixed-coord-controls", "job.json");
    require_v(eq_str(old.at("status"), "PASS") && js::equal(old.at("status"), author.at("status")) && js::equal(old, author) &&
                  util::read_file(pjoin(incidence, "mixed-coord-replay/result.json")) == util::read_file(pjoin(incidence, "mixed-review-1/result.json")),
              "6240 independent baseline changed");
    const js::Value& old_global = old.at("global");
    js::Value initial = initial_prices(old_global);
    save_result(output, "initial.json", initial);

    js::Value source = checked("sign-5746/coord-joint-review");
    bool consumed = eq_str(source.at("status"), "PASS") && js::equal(source, checked("sign-5746/joint-review-1"));
    for (const char* key : {"M26", "M27_a22", "credit22"}) consumed = consumed && js::equal(source.at("global").at(key), old_global.at(key));
    {
        const js::Value& row = source.at("a22").at("tally").at("row");
        bool same_row = row.is_array() && row.arr.size() == 4;
        for (size_t i = 0; same_row && i < 4; i++) {
            auto v = py_long(row.arr[i]);
            same_row = v.has_value() && *v == ANCHOR[i];
        }
        consumed = consumed && same_row;
    }
    require_v(consumed, "missing consumed a22 price");
    Added23 added23 = use_a23_gap(old, source.at("a23"));
    SignContext context = parent_context();
    Joint& joint = *context.joint;
    Q old22 = fr_of(old_global.at("credit22")), old23 = fr_of(old_global.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(old22, old23)), old_global), "original all-branch assembly changed");
    const js::Value& old_assembly = old_global.at("assembly");
    {
        std::vector<Q> prefix;
        for (const js::Value& v : old_assembly.at("prefix_25").arr) prefix.push_back(fr_of(v));
        require_v(prefix.size() > 22, "wrong common prefix branches");
        size_t arg = 0;
        for (size_t i = 1; i < prefix.size(); i++)
            if (prefix[i] > prefix[arg]) arg = i;
        long equal_count = 0;
        for (const Q& v : prefix) equal_count += v == prefix[22] ? 1 : 0;
        require_v(arg == 22 && equal_count == 1 && fr_of(old_assembly.at("branches").at("M=26").at("compact prefix")) == fr_of(old_global.at("M26")) &&
                      fr_of(old_assembly.at("caps").at("22").at("larger >= cut")) == fr_of(old_global.at("M27_a22")) &&
                      fr_of(old_assembly.at("caps").at("23").at("larger >= 2.41")) == fr_of(old_global.at("M27_a23")),
                  "wrong common prefix branches");
    }
    EdgeBound rank = checked_bound(*context.prepared, true, true);
    DegreeProfile profile = degree_profile(rank, true);
    {
        js::Value floors_json = js::Value::object();
        for (const auto& kv : profile.floors) floors_json.set(std::to_string(kv.first), jlong(kv.second));
        require_v(rank.population == 22 && rank.edge_floor == ANCHOR[0] && js::equal(rank.json, source.at("a22").at("rank_bound")) &&
                      js::equal(floors_json, source.at("a22").at("induced_floors_by_size")),
                  "unverified a22 deletion floors");
    }
    const long maximum = profile.by_edges.at(ANCHOR[0]).first, before = profile.by_edges.at(ANCHOR[0]).second;
    const long cap_wedges = wedge_cap(ANCHOR[0], profile.floors.at(21), profile.floors.at(20));
    require_v(maximum == 7 && cap_wedges < ANCHOR[1] && ANCHOR[1] <= before, "cheap wedge test did not clear the anchor");
    profile.by_edges[ANCHOR[0]] = {maximum, cap_wedges};
    js::Value layers = js::Value::array();
    layers.push(context.parent.at("layers").arr.at(0));
    layers.push(checked("sign-5746/full-review-2").at("layer"));
    js::Value proof22 = sign_passage(context, layers, false, rank.edge_floor, &profile.by_edges);
    const js::Value& tally = proof22.at("tally");
    const js::Value& sealed_tally = source.at("a22").at("tally");
    Q new22 = fr_of(proof22.at("global").at("credit22"));
    Q added22 = new22 - old22;
    require_v(int_eq(tally.at("cases").at("visited"), 173436) && int_eq(sealed_tally.at("cases").at("visited"), 173436) &&
                  added22 == fr_of(tally.at("credit")) - fr_of(sealed_tally.at("credit")) && fr_of(tally.at("credit")) - fr_of(sealed_tally.at("credit")) >= Q(0),
              "a22 price or unchanged coverage did not reconcile");
    Evaluation current = joint.evaluate(new22, old23 + added23.added);
    Q old_cap = fr_of(old_assembly.at("L"));
    const Q& new_cap = current.assembly.L;
    bool not_worse = new_cap <= old_cap;
    for (int i = 0; i < 3; i++) not_worse = not_worse && cap_value(current, i) <= fr_of(old_global.at(CAPS[i]));
    require_v(not_worse, "a priced branch became worse");
    Arb gain = density(old_cap) - density(new_cap);
    std::vector<std::string> interval = new_cap < old_cap ? decimal_bracket(gain, 45) : std::vector<std::string>{"0", "0"};
    require_v(new_cap == old_cap || Q::parse(interval[0]) > Q(0), "unresolved strict gain");
    PriceResult r;
    js::Value a22 = js::Value::object();
    a22.set("old_relaxed_row", jrow(ANCHOR[0], ANCHOR[1], ANCHOR[2], ANCHOR[3]));
    a22.set("old_wedge_cap", jlong(before));
    a22.set("new_wedge_cap", jlong(cap_wedges));
    a22.set("rank_bound", rank.json);
    {
        js::Value floors_json = js::Value::object();
        for (const auto& kv : profile.floors) floors_json.set(std::to_string(kv.first), jlong(kv.second));
        a22.set("floors", floors_json);
    }
    a22.set("tally", tally);
    a22.set("added", jq(added22));
    js::Value intervals = js::Value::object();
    js::Value binding = js::Value::array();
    for (int i = 0; i < 3; i++) {
        intervals.set(CAPS[i], dbj(density(cap_value(current, i)), 47));
        if (cap_value(current, i) == new_cap) {
            binding.push(jstr(CAPS[i]));
            r.binding.push_back(CAPS[i]);
        }
    }
    js::Value out = js::Value::object();
    out.set("source", jlong(6240));
    out.set("request", jlong(6221));
    out.set("initial", initial);
    out.set("a22", a22);
    out.set("a23", added23.json);
    out.set("global", evaluation_json(current));
    out.set("new_branch_intervals", intervals);
    out.set("binding", binding);
    out.set("old_density_interval", dbj(density(old_cap), 45));
    out.set("new_density_interval", dbj(density(new_cap), 45));
    out.set("gain_interval", jstrs(interval));
    out.set("clears_1e_15", jbool(Q::parse(interval[0]) >= gain_q()));
    out.set("strict_gain", jbool(new_cap < old_cap));
    r.json = out;
    r.strict_gain = new_cap < old_cap;
    r.strict_15dp = current.strict_15dp;
    r.gain_interval = jstrs(interval);
    return r;
}
}  // namespace

std::string joint_run(const std::string& output, bool replay, const std::string& stage) {
    PriceResult result = price(output);
    std::string status = result.strict_gain ? "LOCAL PASS" : "NO GLOBAL GAIN";
    if (replay) {
        js::Value prior = checked("incidence-6144/joint-6221/" + stage);
        bool same = status == "LOCAL PASS" && eq_str(prior.at("status"), "LOCAL PASS");
        size_t others = 0;
        for (size_t i = 0; i < prior.keys.size(); i++) {
            if (prior.keys[i] == "status") continue;
            others++;
            const js::Value* mine = result.json.get(prior.keys[i]);
            same = same && mine && js::equal(*mine, prior.vals[i]);
        }
        require_v(same && others == result.json.keys.size(), "staged joint price changed");
        const std::string child = util::join(output, "original-6204");
        util::mkdir_new(child);
        mixed_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/incidence-6144/mixed-coord-replay/result.json")),
                  "immutable 6204 chain did not reproduce");
        status = "PASS";
    }
    js::Value out = result.json;
    out.set("status", jstr(status));
    save_result(output, "result.json", out);
    std::string names;
    for (size_t i = 0; i < result.binding.size(); i++) names += (i ? "," : "") + result.binding[i];
    return std::string("D4 6221 ") + (replay ? "REPLAY" : "GATE") + ": " + status + " < " + result.strict_15dp + "; binding " + names + "; gain " + js::py_repr(result.gain_interval);
}

}  // namespace d4s::price
