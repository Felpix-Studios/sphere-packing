// Ports of schur/residual-5555/four-6047/price_four.py (KEYS, low_spectrum, check_core, check_profile, screen),
// four-6047/assemble_four.py (Four, inclusive_certificate, gain_status, assemble), rank-6010/price_rank.py (strengthened,
// nonneighbor_budget, minorant_floor, rank_minorant, Rank.costs, scan), sole-6051/price_sole.py (ROW, DEGREES, profile_price)
// and rank-6080/assemble_rank.py (Hereditary, check_sole, all_prices, assemble).
#include <algorithm>

#include "chain.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4s::price {

namespace {
js::Value dbj(const Arb& x, int digits) { return dbracket_json(decimal_bracket(x, digits)); }
bool same_without_status(const js::Value& stage, const js::Value& report) {
    bool same = true;
    size_t others = 0;
    for (size_t i = 0; i < stage.keys.size(); i++) {
        if (stage.keys[i] == "status") continue;
        others++;
        const js::Value* mine = report.get(stage.keys[i]);
        same = same && mine && js::equal(*mine, stage.vals[i]);
    }
    return same && others == report.keys.size();
}
js::Value with_status(const js::Value& v, const char* status) {
    js::Value r = v;
    r.set("status", js::Value::str(status));
    return r;
}
std::vector<long> longs_of(const js::Value& arr) {
    std::vector<long> out;
    for (const js::Value& v : arr.arr) {
        require_v(v.is_int(), "noninteger value in a profile");
        out.push_back((long)v.as_i64());
    }
    return out;
}
Histogram hist_of(const js::Value& arr) {
    std::vector<long> v = longs_of(arr);
    require_v(v.size() == 4, "invalid histogram");
    return {v[0], v[1], v[2], v[3]};
}
js::Value jtuple3(const std::array<long, 3>& t) { return jl({t[0], t[1], t[2]}); }
}  // namespace

Q gain_gate() { return Q(1, GAIN_GATE_DEN); }

// ---------------------------------------------------------------- price_four.py
static std::vector<long> degrees_of(std::initializer_list<std::pair<long, int>> runs) {
    std::vector<long> out;
    for (const auto& r : runs)
        for (int i = 0; i < r.second; i++) out.push_back(r.first);
    return out;
}

const std::map<AnchorKey, FourKey> FOUR_KEYS = {
    {{69, 424, degrees_of({{8, 14}, {5, 2}, {4, 1}, {2, 6}})}, {31, 1056, {0, 0, 6, 0}}},
    {{69, 424, degrees_of({{8, 13}, {7, 2}, {4, 2}, {2, 6}})}, {31, 1056, {0, 0, 6, 0}}},
    {{69, 422, degrees_of({{8, 13}, {7, 2}, {3, 4}, {2, 4}})}, {29, 1056, {0, 0, 4, 4}}},
    {{69, 409, degrees_of({{8, 13}, {4, 7}, {2, 3}})}, {16, 1056, {0, 0, 3, 0}}},
};

LowSpectrum low_spectrum(const Histogram& histogram) {
    LowSpectrum out;
    if (histogram == Histogram{0, 0, 4, 4}) {
        const FourFour& ff = four_four();
        out.signatures = ff.signatures;
        out.info = ff.info;
        return out;
    }
    js::Value unsupported = js::Value::object();
    unsupported.set("status", jstr("UNSUPPORTED RETAINED"));
    if (histogram != Histogram{0, 0, 6, 0} && histogram != Histogram{0, 0, 3, 0}) {
        out.info = unsupported;
        return out;
    }
    const std::optional<ReverseData>& data = reverse_signatures(histogram[0], histogram[1], histogram[2], histogram[3], INDEPENDENCE);
    if (!data) {
        out.info = unsupported;
        return out;
    }
    js::Value info = js::Value::object();
    info.set("status", jstr("EXHAUSTIVE"));
    info.set("orbits", js::Value::integer(data->reps));
    info.set("placements", js::Value::integer(data->attached));
    info.set("signatures", js::Value::integer((long long)data->signatures.size()));
    out.signatures = data->signatures;
    out.info = info;
    return out;
}

CoreCheck check_core(const Census& census, long edges, long allowance, const std::vector<long>& degrees, const Signature& signature) {
    const long internal = std::get<0>(signature), low_triangles = std::get<1>(signature);
    const Costs& costs = std::get<2>(signature);
    std::vector<long> high, low;
    long low_sum = 0;
    for (long d : degrees) {
        if (d >= 4) high.push_back(d);
        else {
            low.push_back(d);
            low_sum += d;
        }
    }
    const long crosses = low_sum - 2 * internal;
    const long core_edges = edges - low_sum + internal;
    long last_zero = 0;
    for (size_t i = 0; i < costs.size(); i++)
        if (costs[i] == 0) last_zero = (long)i;
    const long alpha = INDEPENDENCE - last_zero;
    const long triangles = allowance - low_triangles;
    require_v(0 <= alpha && alpha <= INDEPENDENCE && crosses >= 0 && core_edges >= 0 && triangles >= 0, "inconsistent signature budgets");
    const CoreDegrees& data = core_degrees(high, crosses, (long)low.size());
    js::Value record = js::Value::object();
    record.set("signature", jsig(signature));
    record.set("crosses", js::Value::integer(crosses));
    record.set("core_edges", js::Value::integer(core_edges));
    record.set("core_alpha", js::Value::integer(alpha));
    record.set("core_triangle_allowance", js::Value::integer(triangles));
    record.set("core_nodes", js::Value::integer(data.nodes));
    CoreCheck out;
    if (!data.allocations) {
        record.set("survives", jbool(true));
        record.set("incomplete", jbool(true));
        record.set("core_allocations", js::Value::null());
        record.set("passing_allocations", js::Value::null());
        out.json = record;
        out.survives = true;
        out.incomplete = true;
        return out;
    }
    long accept = 0;
    js::Value witness = js::Value::null();
    std::optional<long> min_floor, min_incidence;
    std::map<std::string, long> failures;
    for (const std::vector<long>& remaining : *data.allocations) {
        CoreBudget cb = core_budget(census.table, remaining, core_edges, alpha, triangles);
        if (cb.triangle_floor) min_floor = min_floor ? std::min(*min_floor, *cb.triangle_floor) : *cb.triangle_floor;
        if (alpha) {
            long incidence = 0;
            for (long d : remaining) incidence += sign::balanced(d, alpha, 2);
            min_incidence = min_incidence ? std::min(*min_incidence, incidence) : incidence;
        }
        if (cb.passes) {
            accept++;
            if (witness.is_null()) {
                witness = js::Value::object();
                witness.set("degrees", jl(remaining));
                for (size_t i = 0; i < cb.bounds.keys.size(); i++) witness.set(cb.bounds.keys[i], cb.bounds.vals[i]);
            }
        } else {
            failures[cb.reason]++;
        }
    }
    long failed = 0;
    for (const auto& kv : failures) failed += kv.second;
    require_v((long)data.allocations->size() == accept + failed, "incomplete high-core allocation checks");
    js::Value fj = js::Value::object();
    for (const auto& kv : failures) fj.set(kv.first, js::Value::integer(kv.second));
    record.set("survives", jbool(accept != 0));
    record.set("incomplete", jbool(false));
    record.set("core_allocations", js::Value::integer((long long)data.allocations->size()));
    record.set("passing_allocations", js::Value::integer(accept));
    record.set("min_triangle_floor", min_floor ? js::Value::integer(*min_floor) : js::Value::null());
    record.set("min_incident_triangle_sum", min_incidence ? js::Value::integer(*min_incidence) : js::Value::null());
    record.set("first_core_witness", witness);
    record.set("failures", fj);
    out.json = record;
    out.survives = accept != 0;
    out.incomplete = false;
    out.core_allocations = (long)data.allocations->size();
    out.failures = failures;
    return out;
}

namespace {
// check_profile(census, profile): the profile is one JSON record of price_slots
js::Value check_profile(Census& census, const js::Value& profile) {
    const std::vector<long> row = longs_of(profile.at("row"));
    require_v(row.size() == 4, "wrong four-key profile");
    const long edges = row[0], wedges = row[1], triangles = row[2], ones = row[3];
    const std::vector<long> degrees = longs_of(profile.at("degrees"));
    const Histogram histogram = hist_of(profile.at("histogram"));
    auto key = FOUR_KEYS.find({edges, wedges, degrees});
    require_v((long)degrees.size() == NEAR && histogram == low_histogram(degrees) && key != FOUR_KEYS.end() && key->second.triangles == triangles && key->second.ones == ones &&
                  key->second.histogram == histogram,
              "wrong four-key profile");
    LowSpectrum spectrum = low_spectrum(histogram);
    js::Value out = profile;
    if (!spectrum.signatures) {
        out.set("spectrum", spectrum.info);
        out.set("survives", jbool(true));
        out.set("incomplete", jbool(true));
        out.set("core_checks", js::Value::array());
        return out;
    }
    {
        std::set<Signature> unique(spectrum.signatures->begin(), spectrum.signatures->end());
        require_v(eq_str(spectrum.info.at("status"), "EXHAUSTIVE") && int_eq(spectrum.info.at("signatures"), (long long)spectrum.signatures->size()) && unique.size() == spectrum.signatures->size(),
                  "missing or duplicate checked signatures");
    }
    js::Value core_checks = js::Value::array();
    long survivors = 0;
    bool any_incomplete = false;
    for (const Signature& signature : *spectrum.signatures) {
        if (!feasible_for(census, edges, wedges, triangles, histogram, signature)) continue;
        CoreCheck cc = check_core(census, edges, triangles, degrees, signature);
        core_checks.push(cc.json);
        survivors += cc.survives ? 1 : 0;
        any_incomplete = any_incomplete || cc.incomplete;
    }
    if (!profile.at("signature").is_null()) {
        bool found = false;
        for (const js::Value& r : core_checks.arr) found = found || js::equal(r.at("signature"), profile.at("signature"));
        require_v(found, "lost the old signature");
    }
    out.set("spectrum", spectrum.info);
    out.set("survives", jbool(survivors != 0));
    out.set("incomplete", jbool(any_incomplete));
    out.set("core_checks", core_checks);
    out.set("surviving_signatures", js::Value::integer(survivors));
    return out;
}
}  // namespace

js::Value four_screen() {
    Tags census;
    js::Value sealed = checked("tags-5975/review-1");
    js::Value stage = checked("tags-5975/stage-1");
    require_v(js::equal(sealed, with_status(stage, "PASS")) && eq_str(stage.at("status"), "LOCAL PASS") && int_eq(sealed.at("source"), 5971), "missing immutable full-domain fallback");
    Q credit = fr_of(sealed.at("tally").at("credit"));
    Q limit = credit * census.scale;
    require_v(limit.is_integer() && fr_of(sealed.at("tally").at("old_credit")) * census.scale == census.incumbent, "invalid 5975 price");
    auto gate = price_slots(census, limit, [&census](long e, long w, long t, const std::vector<long>& d, const Histogram& h) { return census.Tags::admissible_degree(e, w, t, d, h); });
    js::Value rank = checked("rank-6010/probe-1");
    js::Value projected = js::Value::array();
    for (const js::Value& item : rank.at("ties").arr) {
        js::Value p = js::Value::object();
        for (const char* f : {"row", "degrees", "histogram", "signature"}) p.set(f, item.at(f));
        projected.push(p);
    }
    js::Value mine = js::Value::array();
    for (const js::Value& item : gate.second.arr) {
        js::Value p = js::Value::object();
        for (const char* f : {"row", "degrees", "histogram", "signature"}) p.set(f, item.at(f));
        mine.push(p);
    }
    require_v(int_eq(rank.at("source"), 5975) && eq_str(rank.at("status"), "SCOPED SURVIVOR") && fr_of(rank.at("exact_credit")) == credit && int_eq(rank.at("slots"), gate.first) && gate.first == 967 &&
                  gate.second.arr.size() == FOUR_KEYS.size() && js::equal(mine, projected),
              "the original full-domain and rank frontiers differ");
    {
        std::set<AnchorKey> keys, want;
        for (const js::Value& item : gate.second.arr) {
            const std::vector<long> row = longs_of(item.at("row"));
            keys.insert({row[0], row[1], longs_of(item.at("degrees"))});
        }
        for (const auto& kv : FOUR_KEYS) want.insert(kv.first);
        require_v(keys == want, "unexpected incumbent keys");
    }
    js::Value records = js::Value::array();
    long survivors = 0;
    for (const js::Value& profile : gate.second.arr) {
        js::Value record = check_profile(census, profile);
        survivors += truthy(record.at("survives")) ? 1 : 0;
        records.push(record);
    }
    js::Value out = js::Value::object();
    out.set("status", jstr(survivors ? "SCOPED SURVIVOR" : "INCUMBENT PRICE EXCLUDED"));
    out.set("source", js::Value::integer(5975));
    out.set("exact_credit", jq(credit));
    out.set("rows_tested", js::Value::integer(gate.first));
    out.set("profiles", records);
    out.set("survivors", js::Value::integer(survivors));
    out.set("search_nodes", js::Value::integer(census.visits));
    return out;
}

// ---------------------------------------------------------------- assemble_four.py
namespace {
bool four_slot(long edges, long wedges) { return (edges == 69 && (wedges == 424 || wedges == 422 || wedges == 409)); }
bool excluded(long edges, long wedges, long triangles, const std::vector<long>& degrees) {
    require_v((long)degrees.size() == NEAR && edges >= 0 && wedges >= 0 && triangles >= 0, "nonintegral or invalid exclusion key");
    for (long d : degrees) require_v(d >= 0, "nonintegral or invalid exclusion key");
    auto it = FOUR_KEYS.find({edges, wedges, degrees});
    return it != FOUR_KEYS.end() && triangles <= it->second.triangles;
}

std::string gain_status(const std::vector<std::string>& interval) {
    Q lower = Q::parse(interval[0]), upper = Q::parse(interval[1]);
    require_v(lower <= upper, "invalid outward gain interval");
    if (lower >= gain_gate()) return "LOCAL PASS";
    return upper < gain_gate() ? "BELOW GAIN GATE" : "GAIN GATE UNRESOLVED";
}
}  // namespace

Four::Four() {
    fallback = checked("tags-5975/review-1");
    js::Value stage = checked("tags-5975/stage-1");
    require_v(eq_str(stage.at("status"), "LOCAL PASS") && js::equal(fallback, with_status(stage, "PASS")) && int_eq(fallback.at("source"), 5971), "missing 6030 fallback");
    Q old = fr_of(fallback.at("tally").at("old_credit")) * scale;
    Q current = fr_of(fallback.at("tally").at("credit")) * scale;
    require_v(old == incumbent && current > old && current.is_integer(), "wrong fallback credit");
    incumbent = current;
}

NewLow Four::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    if (four_slot(edges, wedges) && excluded(edges, wedges, triangles, degrees)) return {false, std::nullopt};
    return Tags::admissible_degree(edges, wedges, triangles, degrees, histogram);
}

std::optional<Witness> Four::witness(long edges, long wedges, long triangles) {
    if (!four_slot(edges, wedges)) return Tags::witness(edges, wedges, triangles);
    return admitted_witness(edges, wedges, triangles);
}

namespace {
js::Value inclusive_certificate(const js::Value& tally) {
    Four census;
    Q best = fr_of(tally.at("credit")) * census.scale;
    Q ceiling = fr_of(tally.at("price_ceiling")) * census.scale;
    require_v(best.is_integer() && ceiling.is_integer() && census.incumbent < best && best < ceiling, "invalid stage price range");
    std::vector<Census::RowItem> full = sorted_rows(census, ceiling - Q(1));
    const js::Value& tested_v = tally.at("rows_tested");
    require_v(tested_v.is_int(), "invalid tested count");
    const long tested = (long)tested_v.as_i64();
    bool dominance = 0 < tested && tested <= (long)full.size();
    for (size_t i = (size_t)std::max(tested, 0L); dominance && i < full.size(); i++) dominance = full[i].score >= best;
    require_v(int_eq(tally.at("slots_below_ceiling"), (long long)full.size()) && unique_slots(full) && dominance, "a slot was omitted without exact dominance");
    std::vector<Census::RowItem> strict = sorted_rows(census, best - Q(1));
    require_v(!strict.empty() && unique_slots(strict), "invalid strictly cheaper slot coverage");
    for (const auto& r : strict) {
        const long upper = census.allowed_triangle_max(r.edges, r.wedges, best - Q(1));
        auto sc = census.price(r.edges, r.wedges, upper);
        require_v(upper >= r.triangles && r.score <= sc.first && sc.first < best && !census.witness(r.edges, r.wedges, upper).has_value(), "a strictly cheaper price slot survives");
    }
    auto equal = price_slots(census, best, [&census](long e, long w, long t, const std::vector<long>& d, const Histogram& h) { return census.Four::admissible_degree(e, w, t, d, h); });
    const js::Value& selected = tally.at("minimizing_relaxed_profile");
    bool tied = false;
    for (const js::Value& item : equal.second.arr) {
        const js::Value& r = item.at("row");
        const js::Value& sr = selected.at("row");
        tied = tied || (js::equal(item.at("degrees"), selected.at("degrees")) && js::equal(r.at(0), sr.at(0)) && js::equal(r.at(1), sr.at(1)) && r.at(2).as_i64() >= sr.at(2).as_i64() &&
                        js::equal(r.at(3), sr.at(3)));
    }
    require_v(tied && equal.first >= (long)strict.size(), "the exact minimum is missing from the inclusive frontier");
    js::Value out = js::Value::object();
    out.set("slots_under_headroom", js::Value::integer((long long)full.size()));
    out.set("search_tested", js::Value::integer(tested));
    out.set("exact_dominance", js::Value::integer((long long)full.size() - tested));
    out.set("strictly_cheaper_slots_rechecked", js::Value::integer((long long)strict.size()));
    out.set("inclusive_slots_rechecked", js::Value::integer(equal.first));
    out.set("frontier_nodes", js::Value::integer(census.visits));
    out.set("ties", equal.second);
    return out;
}
}  // namespace

std::string four_assemble(const std::string& output, bool replay) {
    js::Value probe = checked("four-6047/probe-1");
    bool all_complete = true;
    for (const js::Value& item : probe.at("profiles").arr) all_complete = all_complete && !truthy(item.at("incomplete"));
    require_v(eq_str(probe.at("status"), "INCUMBENT PRICE EXCLUDED") && int_eq(probe.at("survivors"), 0) && int_eq(probe.at("rows_tested"), 967) && all_complete &&
                  js::equal(four_screen(), probe),
              "the four exclusions did not reproduce");
    Four census;
    const js::Value& old = census.fallback.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L"));
    Q a22 = std::max(fr_of(old.at("M26")), fr_of(old.at("M27_a22")));
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22 && fr_of(probe.at("exact_credit")) * census.scale == census.incumbent, "invalid frozen cap or exact credit");
    js::Value tally = reprice(census, old_cap - a22);
    js::Value coverage = inclusive_certificate(tally);
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "6030 assembly arithmetic changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& new_cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= new_cap && new_cap < old_cap,
              "a frozen a22 cap changed or no strict cap gain");
    Arb before = density(old_cap), after = density(new_cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), after_interval = decimal_bracket(after, 30);
    std::vector<std::string> gain = decimal_bracket(before - after, 45);
    std::string status = gain_status(gain);
    require_v(js::equal(dbracket_json(before_interval), census.fallback.at("new_density_interval")), "6030 outward interval changed");
    if (status == "LOCAL PASS") require_v(Q::parse(after_interval[1]) < Q::parse(before_interval[0]), "non-disjoint outward density intervals");
    js::Value competitors = js::Value::object();
    for (const char* key : {"M26", "M27_a22", "M27_a23"}) {
        const Q& value = std::string(key) == "M26" ? nw.M26 : std::string(key) == "M27_a22" ? nw.M27_a22 : nw.M27_a23;
        js::Value c = js::Value::object();
        c.set("L", jq(value));
        c.set("density_interval", dbj(density(value), 45));
        competitors.set(key, c);
    }
    js::Value report = js::Value::object();
    report.set("source", js::Value::integer(6030));
    report.set("probe_source", js::Value::integer(6050));
    report.set("global", evaluation_json(nw));
    report.set("tally", tally);
    report.set("coverage", coverage);
    report.set("competitors", competitors);
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(after_interval));
    report.set("required_gain", jq(gain_gate()));
    report.set("gain_interval", dbracket_json(gain));
    report.set("remaining_a23_only_density_headroom", dbj(after - density(a22), 30));
    if (replay) {
        js::Value stage = checked("four-6047/stage-6051");
        require_v(status == "LOCAL PASS" && eq_str(stage.at("status"), "LOCAL PASS") && same_without_status(stage, report), "stage repricing changed or gain did not clear 1e-15");
        const std::string child = util::join(output, "original-5975");
        util::mkdir_new(child);
        tags_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/tags-5975/review-1/result.json")), "immutable 5975 replay did not reproduce");
        status = "PASS";
    }
    save_result(output, "result.json", with_status(report, status.c_str()));
    return std::string("D4 FOUR-KEY ") + (replay ? "REPLAY" : "SELECTION") + ": " + status + " < " + nw.strict_15dp + "; " + std::to_string(coverage.at("ties").arr.size()) +
           " exact-price profiles";
}

// ---------------------------------------------------------------- price_rank.py
Options strengthened(const Options& options, const std::vector<long>& floors) {
    Options out;
    for (const auto& kv : options) {
        const long degree = kv.first;
        out[degree] = {kv.second[0], std::max(kv.second[1], floors.at(floors.size() - 1 - (size_t)degree)), kv.second[2]};
    }
    return out;
}

long nonneighbor_budget(long size, long edges, long wedges, long triangles) { return (size - 2) * edges - 2 * wedges + 3 * triangles; }

std::optional<long> minorant_floor(long edges, long wedges, long maximum) {
    require_v(edges >= 0 && wedges >= 0 && maximum >= 0 && maximum < NEAR, "invalid integer slot or degree cap");
    if (maximum > 11) return std::nullopt;
    const long numerator = 432124 - 10984 * edges + 782 * wedges;
    return -floor_div(-numerator, 924);
}

std::vector<long> rank_minorant(const std::vector<long>& floors) {
    std::vector<long> out;
    for (long degree = 0; degree < 13; degree++)
        out.push_back(308 * std::max(floors.at((size_t)(22 - degree)), sign::balanced(22 - degree, 4, 2)) - (18788 - 2341 * degree + 83 * degree * degree));
    return out;
}

js::Value rank_costs_json(const RankCosts& c) {
    js::Value r = js::Value::object();
    r.set("rank_and_balanced_floor", js::Value::integer(c.rank_and_balanced_floor));
    r.set("old_nonneighbor_floor", js::Value::integer(c.old_nonneighbor_floor));
    r.set("new_nonneighbor_floor", js::Value::integer(c.new_nonneighbor_floor));
    r.set("budget", js::Value::integer(c.budget));
    r.set("rank_minorant_triangle_floor", c.rank_minorant_triangle_floor ? js::Value::integer(*c.rank_minorant_triangle_floor) : js::Value::null());
    return r;
}

// ---------------------------------------------------------------- assemble_rank.Hereditary
namespace {
const char* SEALED_6051 = "four-6047/coord-replay-6051";
}

Hereditary::Hereditary() {
    independent = checked(SEALED_6051);
    checked("four-6047/coord-controls-6051", "job.json");
    js::Value author = checked("four-6047/review-6051");
    js::Value stage = checked("four-6047/stage-6051");
    const std::string base = pjoin(paths().schur, "residual-5555/four-6047");
    require_v(js::equal(independent, author) && js::equal(author, with_status(stage, "PASS")) && eq_str(stage.at("status"), "LOCAL PASS") && int_eq(independent.at("source"), 6030) &&
                  int_eq(independent.at("probe_source"), 6050) && util::read_file(pjoin(base, "coord-replay-6051/result.json")) == util::read_file(pjoin(base, "review-6051/result.json")),
              "6051 independent proof did not match the author");
    Q prior_credit = fr_of(independent.at("tally").at("old_credit")) * scale;
    Q credit = fr_of(independent.at("tally").at("credit")) * scale;
    require_v(prior_credit == incumbent && incumbent < credit && credit.is_integer(), "wrong 6051 price");
    incumbent = credit;
    const js::Value& table = this->base.at("a23").at("induced_floors_by_size");
    bool keys_ok = table.is_object() && table.keys.size() == (size_t)NEAR;
    for (long size = 0; keys_ok && size < NEAR; size++) keys_ok = table.get(std::to_string(size)) != nullptr;
    require_v(keys_ok, "rank floor key set changed");
    rank_floors.clear();
    for (long size = 0; size < NEAR; size++) {
        const js::Value& v = table.at(std::to_string(size));
        require_v(v.is_int(), "sealed a23 rank floor changed");
        rank_floors.push_back((long)v.as_i64());
    }
    for (long size = 0; size < NEAR; size++)
        require_v(0 <= rank_floors[(size_t)size] && rank_floors[(size_t)size] <= comb(size, 2) && rank_floors[(size_t)size] == floors.at(size), "sealed a23 rank floor changed");
    std::vector<long> gaps = rank_minorant(rank_floors);
    const std::vector<long> expected = {0, 102, 346, 424, 336, 390, 278, 0, 172, 178, 18, 0};
    require_v(std::vector<long>(gaps.begin(), gaps.begin() + 12) == expected && gaps[12] == -184, "6022 minorant or its range changed");
}

const Options& Hereditary::options(long edges, long triangles) {
    const std::array<long, 2> k = {edges, triangles};
    auto it = hereditary_options_.find(k);
    if (it != hereditary_options_.end()) return it->second;
    return hereditary_options_[k] = strengthened(Four::options(edges, triangles), rank_floors);
}

std::optional<long> Hereditary::slot_floor(long edges, long wedges) { return minorant_floor(edges, wedges, degree_caps.at(edges).first); }

RankCosts Hereditary::costs(long edges, long wedges, long triangles, const std::vector<long>& degrees) {
    const Options& baseline = Census::options(edges, triangles);
    const Options& refined = options(edges, triangles);
    bool ok = baseline.size() == refined.size();
    for (long d : degrees) ok = ok && baseline.count(d);
    for (const auto& kv : baseline) ok = ok && refined.count(kv.first);
    require_v(ok, "baseline option missing or option domain changed");
    RankCosts c;
    for (long d : degrees) {
        c.rank_and_balanced_floor += std::max(rank_floors.at((size_t)(22 - d)), sign::balanced(22 - d, 4, 2));
        c.old_nonneighbor_floor += baseline.at(d)[1];
        c.new_nonneighbor_floor += refined.at(d)[1];
    }
    c.budget = nonneighbor_budget(NEAR, edges, wedges, triangles);
    c.rank_minorant_triangle_floor = slot_floor(edges, wedges);
    return c;
}

std::optional<Witness> Hereditary::witness(long edges, long wedges, long triangles) {
    std::optional<long> floor = slot_floor(edges, wedges);
    if (floor && *floor > triangles) return std::nullopt;
    return Four::witness(edges, wedges, triangles);
}

// ---------------------------------------------------------------- price_rank.scan
js::Value scan(Hereditary& census, const Q& limit) {
    require_v(limit.is_integer() && limit > Q(0), "invalid inclusive price");
    std::vector<Census::RowItem> rows = sorted_rows(census, limit);
    require_v(!rows.empty() && unique_slots(rows), "incomplete price slots");
    long skipped = 0, unsupported = 0, entered = 0;
    std::set<AnchorKey> seen;
    js::Value ties = js::Value::array();
    const long after_nodes = census.visits;
    long max_degree = 0;
    for (const auto& r : rows) {
        const long edges = r.edges, wedges = r.wedges, lower = r.triangles;
        const long upper = census.allowed_triangle_max(edges, wedges, limit);
        auto sc = census.price(edges, wedges, upper);
        require_v(upper >= lower && r.score <= sc.first && sc.first <= limit, "invalid inclusive frontier");
        max_degree = std::max(max_degree, census.degree_caps.at(edges).first);
        std::optional<long> floor = census.slot_floor(edges, wedges);
        unsupported += floor ? 0 : 1;
        if (floor && *floor > upper) {
            skipped++;
            continue;
        }
        entered++;
        eligible_degrees(census, edges, wedges, upper, [&](const std::vector<long>& degrees, const Histogram& histogram) {
            NewLow accepted = census.admissible_degree(edges, wedges, upper, degrees, histogram);
            if (!accepted.first) return false;
            const AnchorKey key = {edges, wedges, degrees};
            require_v(sc.first == limit && !seen.count(key), "duplicate or strictly cheaper profile at the certified price");
            seen.insert(key);
            RankCosts costs = census.costs(edges, wedges, upper, degrees);
            require_v(costs.new_nonneighbor_floor <= costs.budget, "survivor violates the nonneighbor budget");
            js::Value item = js::Value::object();
            item.set("row", jrow(edges, wedges, upper, sc.second));
            item.set("degrees", jl(degrees));
            item.set("histogram", jhist(histogram));
            item.set("signature", jopt_sig(accepted.second));
            js::Value cj = rank_costs_json(costs);
            for (size_t i = 0; i < cj.keys.size(); i++) item.set(cj.keys[i], cj.vals[i]);
            ties.push(item);
            return false;
        });
    }
    require_v(skipped + entered == (long)rows.size(), "incomplete inclusive frontier");
    js::Value above = js::Value::array();
    for (long degree = 0; degree <= max_degree; degree++) {
        const long rank = census.rank_floors.at((size_t)degree), paid = sign::balanced(degree, INDEPENDENCE, 2);
        if (rank > paid) above.push(jl({degree, rank, paid}));
    }
    js::Value out = js::Value::object();
    out.set("slots", js::Value::integer((long long)rows.size()));
    out.set("minorant_exclusions", js::Value::integer(skipped));
    out.set("outside_minorant_range_retained", js::Value::integer(unsupported));
    out.set("slots_entered", js::Value::integer(entered));
    out.set("search_nodes", js::Value::integer(census.visits - after_nodes));
    out.set("ties", ties);
    out.set("maximum_degree_cap", js::Value::integer(max_degree));
    out.set("neighbor_floor_strictly_above_paid", above);
    return out;
}

// ---------------------------------------------------------------- price_sole.profile_price
ProfilePrice profile_price(Census& census, long edges, long wedges, long triangles, const std::vector<long>& degrees) {
    const js::Value& table = census.base.at("a23").at("induced_floors_by_size");
    bool keys_ok = table.is_object() && table.keys.size() == (size_t)NEAR;
    for (long size = 0; keys_ok && size < NEAR; size++) keys_ok = table.get(std::to_string(size)) != nullptr;
    require_v(keys_ok, "rank floor scope changed");
    std::vector<long> floors;
    for (long size = 0; size < NEAR; size++) {
        const js::Value& v = table.at(std::to_string(size));
        require_v(v.is_int() && (long)v.as_i64() == census.floors.at(size), "rank floors do not reproduce the inherited a23 table");
        floors.push_back((long)v.as_i64());
    }
    long rank_sum = 0;
    for (long d : degrees) rank_sum += std::max(floors.at((size_t)(22 - d)), sign::balanced(22 - d, 4, 2));
    const long numerator = rank_sum - (NEAR - 2) * edges + 2 * wedges;
    const long floor = std::max(0L, -floor_div(-numerator, 3));
    auto options_at = [&](long allowance) -> std::optional<std::array<long, 3>> {
        Options augmented = strengthened(census.Census::options(edges, allowance), floors);
        for (long d : degrees)
            if (!augmented.count(d)) return std::nullopt;
        std::array<long, 3> sums{};
        for (size_t column = 0; column < 3; column++)
            for (long d : degrees) sums[column] += augmented.at(d)[column];
        return sums;
    };
    auto original_options = options_at(triangles);
    const long original_budget = nonneighbor_budget(NEAR, edges, wedges, triangles);
    std::optional<long> first;
    js::Value slot = js::Value::null();
    for (long allowance = floor; allowance <= wedges / 3; allowance++) {
        auto current = options_at(allowance);
        const std::array<long, 3> budgets = {(NEAR - 3) * allowance, nonneighbor_budget(NEAR, edges, wedges, allowance), 3 * allowance};
        if (current && (*current)[0] <= budgets[0] && (*current)[1] <= budgets[1] && (*current)[2] <= budgets[2]) {
            first = allowance;
            auto sc = census.price(edges, wedges, allowance);
            slot = js::Value::object();
            slot.set("row", jrow(edges, wedges, allowance, sc.second));
            slot.set("price_floor_on_this_key", jq(sc.first / census.scale));
            slot.set("budget", jtuple3(budgets));
            slot.set("cost", jtuple3(*current));
            break;
        }
    }
    ProfilePrice out;
    out.excludes_tie = !first || *first > triangles;
    out.rank_sum = rank_sum;
    out.old_nonneighbor_budget = original_budget;
    out.rank_only_triangle_floor = floor;
    js::Value j = js::Value::object();
    j.set("rank_sum", js::Value::integer(rank_sum));
    j.set("old_nonneighbor_budget", js::Value::integer(original_budget));
    j.set("old_ranked_options", original_options ? jtuple3(*original_options) : js::Value::null());
    j.set("rank_only_triangle_floor", js::Value::integer(floor));
    j.set("first_profile_allowance_not_excluded", first ? js::Value::integer(*first) : js::Value::null());
    j.set("single_key_floor", slot);
    j.set("excludes_tie", jbool(out.excludes_tie));
    out.json = j;
    return out;
}

// ---------------------------------------------------------------- assemble_rank.py
namespace {
const std::array<long, 4> SOLE_ROW = {72, 492, 26, 1046};

std::vector<long> sole_degrees() { return degrees_of({{9, 13}, {3, 7}, {2, 3}}); }

js::Value check_sole(Hereditary& census) {
    js::Value sole = checked("sole-6051/probe-1");
    checked("sole-6051/controls-1", "job.json");
    const js::Value& cores = census.independent.at("coverage").at("ties");
    const std::vector<long> degrees = sole_degrees();
    js::Value row = jrow(SOLE_ROW[0], SOLE_ROW[1], SOLE_ROW[2], SOLE_ROW[3]);
    require_v(cores.arr.size() == 1 && js::equal(cores.arr[0].at("row"), sole.at("row")) && js::equal(sole.at("row"), row) &&
                  js::equal(cores.arr[0].at("degrees"), sole.at("degrees")) && js::equal(sole.at("degrees"), jl(degrees)) && int_eq(sole.at("source"), 6051) &&
                  eq_str(sole.at("status"), "SCOPED TIE EXCLUDED") && fr_of(sole.at("old_price")) * census.scale == census.incumbent,
              "good 6075 target not sealed");
    ProfilePrice cost = profile_price(census, SOLE_ROW[0], SOLE_ROW[1], SOLE_ROW[2], degrees);
    const Options& options = census.options(SOLE_ROW[0], SOLE_ROW[2]);
    long option_sum = 0;
    for (long d : degrees) option_sum += options.at(d)[1];
    require_v(js::equal(cost.json, sole.at("rank_profile_only")) && cost.excludes_tie && option_sum == cost.rank_sum && cost.rank_sum == 633 && cost.old_nonneighbor_budget == 606 &&
                  cost.rank_only_triangle_floor == 35,
              "6075 rank regression failed");
    return cost.json;
}
}  // namespace

js::Value all_prices(Hereditary& census, const js::Value& tally) {
    Q best = fr_of(tally.at("credit")) * census.scale;
    Q ceiling = fr_of(tally.at("price_ceiling")) * census.scale;
    require_v(best.is_integer() && ceiling.is_integer() && census.incumbent < best && best < ceiling, "wrong price or crossover scope");
    std::vector<Census::RowItem> original = sorted_rows(census, ceiling - Q(1));
    require_v(tally.at("rows_tested").is_int(), "invalid tested count");
    const long tested = (long)tally.at("rows_tested").as_i64();
    bool dominance = 0 < tested && tested <= (long)original.size();
    for (size_t i = (size_t)std::max(tested, 0L); dominance && i < original.size(); i++) dominance = original[i].score >= best;
    require_v(int_eq(tally.at("slots_below_ceiling"), (long long)original.size()) && unique_slots(original) && dominance, "an original slot was not covered by pricing or exact dominance");
    js::Value strict = scan(census, best - Q(1));
    js::Value equal = scan(census, best);
    const js::Value& selected = tally.at("minimizing_relaxed_profile");
    bool supported = false;
    for (const js::Value& item : equal.at("ties").arr) {
        const js::Value& r = item.at("row");
        const js::Value& sr = selected.at("row");
        supported = supported || (js::equal(item.at("degrees"), selected.at("degrees")) && js::equal(r.at(0), sr.at(0)) && js::equal(r.at(1), sr.at(1)) &&
                                  r.at(2).as_i64() >= sr.at(2).as_i64() && js::equal(r.at(3), sr.at(3)));
    }
    require_v(strict.at("ties").arr.empty() && strict.at("slots").as_i64() <= equal.at("slots").as_i64() && supported, "the cheaper or equal frontier does not support the minimum");
    js::Value out = js::Value::object();
    out.set("slots_under_headroom", js::Value::integer((long long)original.size()));
    out.set("search_tested", js::Value::integer(tested));
    out.set("exact_dominance", js::Value::integer((long long)original.size() - tested));
    out.set("strict", strict);
    out.set("equal", equal);
    return out;
}

std::string rank_assemble(const std::string& output, bool replay) {
    Hereditary census, audit;
    js::Value regression = check_sole(audit);
    js::Value incumbent = scan(audit, audit.incumbent);
    require_v(int_eq(incumbent.at("slots"), 996) && incumbent.at("ties").arr.empty(), "6051 incumbent not fully excluded by the rank bound");
    const js::Value& old = census.independent.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L"));
    Q a22 = std::max(fr_of(old.at("M26")), fr_of(old.at("M27_a22")));
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22, "no sealed a23 headroom");
    js::Value tally = reprice(census, old_cap - a22);
    js::Value coverage = all_prices(audit, tally);
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "sealed 6051 assembly changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= cap && cap < old_cap,
              "an a22 competitor changed or no strict exact improvement");
    Arb before = density(old_cap), after = density(cap);
    std::vector<std::string> old_interval = decimal_bracket(before, 30), interval = decimal_bracket(after, 30), gain = decimal_bracket(before - after, 45);
    require_v(js::equal(dbracket_json(old_interval), census.independent.at("new_density_interval")) && Q::parse(gain[0]) > Q(0) && Q::parse(interval[1]) < Q::parse(old_interval[0]),
              "strict outward gain unresolved");
    js::Value competitors = js::Value::object();
    for (const char* key : {"M26", "M27_a22", "M27_a23"}) {
        const Q& value = std::string(key) == "M26" ? nw.M26 : std::string(key) == "M27_a22" ? nw.M27_a22 : nw.M27_a23;
        js::Value c = js::Value::object();
        c.set("L", jq(value));
        c.set("density_interval", dbj(density(value), 45));
        competitors.set(key, c);
    }
    js::Value report = js::Value::object();
    report.set("source", js::Value::integer(6051));
    report.set("independent_source", js::Value::integer(6084));
    report.set("rank_sources", jl({6010, 6075}));
    report.set("global", evaluation_json(nw));
    report.set("tally", tally);
    report.set("incumbent_scan", incumbent);
    report.set("coverage", coverage);
    report.set("sole_regression", regression);
    report.set("competitors", competitors);
    report.set("old_density_interval", dbracket_json(old_interval));
    report.set("new_density_interval", dbracket_json(interval));
    report.set("gain_interval", dbracket_json(gain));
    report.set("clears_1e_15", jbool(Q::parse(gain[0]) >= gain_gate()));
    report.set("remaining_a23_only_density_headroom", dbj(after - density(a22), 30));
    if (replay) {
        js::Value stage = checked("rank-6080/stage-1");
        require_v(eq_str(stage.at("status"), "LOCAL PASS") && same_without_status(stage, report), "staged rank price changed");
        const std::string child = util::join(output, "original-6051");
        util::mkdir_new(child);
        four_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, std::string("residual-5555/") + SEALED_6051 + "/result.json")),
                  "immutable 6051 chain did not reproduce");
    }
    save_result(output, "result.json", with_status(report, replay ? "PASS" : "LOCAL PASS"));
    return std::string("D4 FULL RANK ") + (replay ? "REPLAY" : "SELECTION") + ": PASS < " + nw.strict_15dp + "; " + std::to_string(coverage.at("equal").at("ties").arr.size()) +
           " exact-price profiles";
}

}  // namespace d4s::price
