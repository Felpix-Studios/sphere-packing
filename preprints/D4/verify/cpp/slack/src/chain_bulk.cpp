// Ports of schur/residual-5555/thresholds-6091/price_thresholds.py (load_parent, targets, signatures_for, threshold, Bulk, assemble),
// small-6116/price_small.py (typed_profiles, load_parent, inherited_limits, ceiling_coverage), incidence-6144/price_incidence.py
// (forced_graph, forced_counts, Incidence, audit_targets, assemble), cohort-6170/price_cohort.py, pointwise-6179/price_pointwise.py
// and mixed-6204/price_mixed.py.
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
    require_v(arr.is_array(), "expected a list");
    for (const js::Value& v : arr.arr) {
        require_v(v.is_int(), "noninteger value in a profile");
        out.push_back((long)v.as_i64());
    }
    return out;
}
// the integer fields of a JSON number list as Python ints (bool and integral float count like ints; others nullopt)
std::optional<std::vector<long>> py_longs(const js::Value& arr) {
    std::vector<long> out;
    if (!arr.is_array()) return std::nullopt;
    for (const js::Value& v : arr.arr) {
        auto x = py_long(v);
        if (!x) return std::nullopt;
        out.push_back(*x);
    }
    return out;
}
// Python `type(value) is int` for every element (a float, a bool or a string is rejected)
std::optional<std::vector<long>> strict_longs(const js::Value& arr) {
    std::vector<long> out;
    if (!arr.is_array()) return std::nullopt;
    for (const js::Value& v : arr.arr) {
        if (!v.is_int()) return std::nullopt;
        out.push_back((long)v.as_i64());
    }
    return out;
}
js::Value merge(const js::Value& base, const js::Value& extra) {
    js::Value r = base;
    for (size_t i = 0; i < extra.keys.size(); i++) r.set(extra.keys[i], extra.vals[i]);
    return r;
}
js::Value jnull() { return js::Value::null(); }
js::Value jlong(long x) { return js::Value::integer(x); }
js::Value zero_pair() { return jstrs({"0", "0"}); }

// the two-sided frozen comparison of every assemble function
Q max_a22(const js::Value& old) { return std::max(fr_of(old.at("M26")), fr_of(old.at("M27_a22"))); }

js::Value competitors_keys(const Evaluation& nw, const Q& cap) {
    js::Value out = js::Value::array();
    const std::array<std::pair<const char*, const Q*>, 3> items = {{{"M26", &nw.M26}, {"M27_a22", &nw.M27_a22}, {"M27_a23", &nw.M27_a23}}};
    for (const auto& kv : items)
        if (*kv.second == cap) out.push(jstr(kv.first));
    return out;
}
std::string join_names(const js::Value& names) {
    std::string out;
    for (size_t i = 0; i < names.arr.size(); i++) out += (i ? "," : "") + names.arr[i].s;
    return out;
}
std::string gain_gate_status(const std::vector<std::string>& gain, const char* unresolved) {
    if (Q::parse(gain[0]) >= gain_gate()) return "LOCAL PASS";
    return Q::parse(gain[1]) < gain_gate() ? "BELOW GAIN GATE" : unresolved;
}
}  // namespace

// ---------------------------------------------------------------- price_small.py helpers
js::Value typed_json(const TypedProfile& p) {
    js::Value r = js::Value::object();
    r.set("row", jrow(p.row[0], p.row[1], p.row[2], p.row[3]));
    r.set("degrees", jl(p.degrees));
    r.set("histogram", jhist(p.histogram));
    return r;
}

std::vector<TypedProfile> typed_profiles(const Census& census, const js::Value& records, const Q& credit) {
    std::vector<TypedProfile> profiles;
    std::set<AnchorKey> keys;
    for (const js::Value& item : records.arr) {
        auto row = strict_longs(item.at("row"));
        auto degrees = strict_longs(item.at("degrees"));
        auto histogram = strict_longs(item.at("histogram"));
        bool ok = row && degrees && histogram && row->size() == 4 && histogram->size() == 4 && (long)degrees->size() == NEAR;
        if (ok) {
            for (long v : *row) ok = ok && v >= 0;
            for (long v : *degrees) ok = ok && v >= 0;
            for (long v : *histogram) ok = ok && v >= 0;
        }
        require_v(ok, "noninteger or missing tied profile field");
        const long edges = (*row)[0], wedges = (*row)[1], allowance = (*row)[2], ones = (*row)[3];
        const AnchorKey key = {edges, wedges, *degrees};
        bool domain = !keys.count(key) && std::is_sorted(degrees->begin(), degrees->end(), std::greater<long>()) && (*degrees)[0] <= census.degree_caps.at(edges).first;
        long sum = 0, wedge_sum = 0;
        Q reciprocal(0);
        for (long d : *degrees) {
            sum += d;
            wedge_sum += comb(d, 2);
            reciprocal += Q(1, d + 1);
        }
        domain = domain && sum == 2 * edges && wedge_sum == wedges && reciprocal <= Q(INDEPENDENCE);
        if (domain) {
            auto price = census.price(edges, wedges, allowance);
            domain = price.first == credit && price.second == ones && census.allowed_triangle_max(edges, wedges, credit) == allowance &&
                     Histogram{(*histogram)[0], (*histogram)[1], (*histogram)[2], (*histogram)[3]} == low_histogram(*degrees);
        }
        require_v(domain, "a tie lies outside its exact price or degree domain");
        keys.insert(key);
        TypedProfile p;
        p.row = {edges, wedges, allowance, ones};
        p.degrees = *degrees;
        p.histogram = {(*histogram)[0], (*histogram)[1], (*histogram)[2], (*histogram)[3]};
        profiles.push_back(p);
    }
    return profiles;
}

js::Value small_load_parent() {
    js::Value parent = checked("thresholds-6091/review-1");
    js::Value stage = checked("thresholds-6091/stage-1");
    checked("thresholds-6091/controls-1", "job.json");
    require_v(eq_str(stage.at("status"), "LOCAL PASS") && js::equal(parent, with_status(stage, "PASS")) && int_eq(parent.at("source"), 6096) && int_eq(parent.at("request"), 6091) &&
                  parent.at("coverage").at("strict").at("ties").arr.empty() && parent.at("coverage").at("equal").at("ties").arr.size() == 7,
              "missing complete 6123 parent");
    return parent;
}

LimitMap inherited_limits(const js::Value& parent) {
    LimitMap limits;
    for (const js::Value& profile : parent.at("profiles").arr) {
        const js::Value& row = profile.at("row");
        auto degrees = strict_longs(profile.at("degrees"));
        require_v(degrees.has_value() && row.arr.size() >= 2 && row.at(0).is_int() && row.at(1).is_int(), "invalid inherited 6091 prefix");
        const long edges = (long)row.at(0).as_i64(), wedges = (long)row.at(1).as_i64();
        const js::Value& cutoff_v = profile.at("excluded_through");
        require_v(cutoff_v.is_int(), "invalid inherited 6091 prefix");
        const long cutoff = (long)cutoff_v.as_i64();
        const AnchorKey key = {edges, wedges, *degrees};
        long sum = 0, wedge_sum = 0;
        bool nonneg = edges >= 0 && wedges >= 0 && cutoff >= 0;
        for (long d : *degrees) {
            sum += d;
            wedge_sum += comb(d, 2);
            nonneg = nonneg && d >= 0;
        }
        require_v(!limits.count(key) && (long)degrees->size() == NEAR && sum == 2 * edges && nonneg && cutoff <= wedges / 3 && wedge_sum == wedges &&
                      int_eq(profile.at("first_not_excluded"), cutoff + 1),
                  "invalid inherited 6091 prefix");
        limits[key] = cutoff;
    }
    require_v(limits.size() == 5, "lost a 6091 exclusion");
    return limits;
}

js::Value ceiling_coverage(Hereditary& census, const js::Value& tally, const Q& limit) {
    js::Value strict = scan(census, limit - Q(1));
    require_v(strict.at("ties").arr.empty() && js::equal(strict.at("slots"), tally.at("rows_tested")) && js::equal(tally.at("rows_tested"), tally.at("slots_below_ceiling")),
              "a cheaper slot survived the a22 ceiling");
    js::Value out = js::Value::object();
    out.set("slots_under_headroom", strict.at("slots"));
    out.set("search_tested", strict.at("slots"));
    out.set("exact_dominance", jlong(0));
    out.set("strict", strict);
    out.set("equal", jnull());
    return out;
}

// ---------------------------------------------------------------- price_thresholds.py
namespace {
const char* THRESH_SEALED = "rank-6080/review-1";
const std::map<std::array<long, 4>, long> OLD_TIES = {{{69, 424, 32, 1057}, 2}, {{69, 422, 30, 1057}, 1}, {{69, 419, 27, 1057}, 1}, {{69, 409, 17, 1057}, 1}};

js::Value thresholds_load_parent() {
    js::Value parent = checked(THRESH_SEALED);
    js::Value stage = checked("rank-6080/stage-1");
    checked("rank-6080/controls-1", "job.json");
    require_v(eq_str(stage.at("status"), "LOCAL PASS") && js::equal(parent, with_status(stage, "PASS")) && int_eq(parent.at("source"), 6051) && int_eq(parent.at("independent_source"), 6084),
              "missing sealed 6096 parent");
    return parent;
}

std::vector<TypedProfile> thresholds_targets(const Census& census, const js::Value& parent) {
    std::vector<TypedProfile> entries;
    std::set<AnchorKey> keys;
    std::map<std::array<long, 4>, long> counts;
    for (const js::Value& tie : parent.at("coverage").at("equal").at("ties").arr) {
        auto row = strict_longs(tie.at("row"));
        auto degrees = strict_longs(tie.at("degrees"));
        auto histogram = strict_longs(tie.at("histogram"));
        bool ok = row && degrees && histogram && row->size() == 4 && (long)degrees->size() == NEAR && histogram->size() == 4;
        if (ok) {
            for (long v : *row) ok = ok && v >= 0;
            for (long v : *degrees) ok = ok && v >= 0;
            for (long v : *histogram) ok = ok && v >= 0;
        }
        require_v(ok, "invalid source profile integers");
        const long edges = (*row)[0], wedges = (*row)[1], allowance = (*row)[2], ones = (*row)[3];
        const AnchorKey key = {edges, wedges, *degrees};
        const std::array<long, 4> rowkey = {edges, wedges, allowance, ones};
        bool domain = OLD_TIES.count(rowkey) && !keys.count(key) && std::is_sorted(degrees->begin(), degrees->end(), std::greater<long>()) &&
                      (*degrees)[0] <= census.degree_caps.at(edges).first;
        long sum = 0, wedge_sum = 0;
        Q reciprocal(0);
        for (long d : *degrees) {
            sum += d;
            wedge_sum += comb(d, 2);
            reciprocal += Q(1, d + 1);
        }
        domain = domain && sum == 2 * edges && wedge_sum == wedges && reciprocal <= Q(INDEPENDENCE) &&
                 Histogram{(*histogram)[0], (*histogram)[1], (*histogram)[2], (*histogram)[3]} == low_histogram(*degrees);
        if (domain) {
            auto price = census.price(edges, wedges, allowance);
            domain = price.first == census.incumbent && price.second == ones && census.allowed_triangle_max(edges, wedges, census.incumbent) == allowance;
        }
        require_v(domain, "source profile does not match the old exact price");
        keys.insert(key);
        counts[rowkey]++;
        TypedProfile p;
        p.row = rowkey;
        p.degrees = *degrees;
        p.histogram = {(*histogram)[0], (*histogram)[1], (*histogram)[2], (*histogram)[3]};
        entries.push_back(p);
    }
    require_v(counts == OLD_TIES, "incomplete five-profile scope");
    return entries;
}

struct SigSet {
    std::optional<std::vector<Signature>> signatures;
    js::Value info;
};
SigSet signatures_for(const Histogram& histogram) {
    SigSet out;
    if (histogram == Histogram{0, 0, 3, 4}) {
        const Spectrum& colored = color_spectrum(histogram, INDEPENDENCE);
        if (!colored.signatures) {
            out.info = colored.info;
            return out;
        }
        long total = 0;
        bool positive = true;
        for (const auto& item : *colored.signatures) {
            positive = positive && item.second > 0;
            total += item.second;
        }
        require_v(positive && int_eq(colored.info.at("independent"), total), "incomplete colored multiplicities");
        std::vector<Signature> sigs;
        for (const auto& item : *colored.signatures) sigs.push_back(item.first);
        out.signatures = sigs;
        out.info = colored.info;
    } else {
        LowSpectrum low = low_spectrum(histogram);
        out.signatures = low.signatures;
        out.info = low.info;
    }
    if (out.signatures) {
        std::set<Signature> unique(out.signatures->begin(), out.signatures->end());
        require_v(eq_str(out.info.at("status"), "EXHAUSTIVE") && int_eq(out.info.at("signatures"), (long long)out.signatures->size()) && unique.size() == out.signatures->size(),
                  "incomplete or duplicated low spectrum");
        for (const Signature& s : *out.signatures) {
            const long internal = std::get<0>(s), triangles = std::get<1>(s);
            const Costs& costs = std::get<2>(s);
            bool ok = internal >= 0 && triangles >= 0 && 2 * internal <= 2 * histogram[2] + 3 * histogram[3] && 3 * triangles <= histogram[2] + 3 * histogram[3] && !costs.empty() &&
                      (long)costs.size() <= INDEPENDENCE + 1 && costs[0] == 0;
            for (long c : costs) ok = ok && c >= 0;
            require_v(ok, "invalid low signature");
        }
    }
    return out;
}

js::Value threshold(Census& census, const TypedProfile& profile, long* excluded_through) {
    const long edges = profile.row[0], wedges = profile.row[1];
    const long maximum = wedges / 3;
    SigSet low = signatures_for(profile.histogram);
    js::Value report = typed_json(profile);
    report.set("spectrum", low.info);
    report.set("maximum_allowance", jlong(maximum));
    if (!low.signatures) {
        report.set("excluded_through", jlong(-1));
        report.set("first_not_excluded", jlong(0));
        report.set("first_status", jstr("SPECTRUM RETAINED"));
        report.set("allowances", js::Value::array());
        *excluded_through = -1;
        return report;
    }
    js::Value allowances = js::Value::array();
    for (long allowance = 0; allowance <= maximum; allowance++) {
        std::vector<CoreCheck> checks;
        for (const Signature& signature : *low.signatures)
            if (feasible_for(census, edges, wedges, allowance, profile.histogram, signature)) checks.push_back(check_core(census, edges, allowance, profile.degrees, signature));
        std::map<std::string, long> failures;
        js::Value retained = js::Value::array();
        long allocations = 0;
        bool any_complete = false;
        for (const CoreCheck& record : checks) {
            require_v(!record.incomplete || record.survives, "incomplete allocation was rejected");
            if (!record.incomplete) {
                allocations += record.core_allocations;
                for (const auto& kv : record.failures) failures[kv.first] += kv.second;
            }
            if (record.survives) {
                retained.push(record.json);
                any_complete = any_complete || !record.incomplete;
            }
        }
        js::Value fj = js::Value::object();
        for (const auto& kv : failures) fj.set(kv.first, jlong(kv.second));
        js::Value entry = js::Value::object();
        entry.set("allowance", jlong(allowance));
        entry.set("eligible_signatures", jlong((long)checks.size()));
        entry.set("core_allocations", jlong(allocations));
        entry.set("failures", fj);
        entry.set("retained", retained);
        allowances.push(entry);
        if (!retained.arr.empty()) {
            report.set("excluded_through", jlong(allowance - 1));
            report.set("first_not_excluded", jlong(allowance));
            report.set("first_status", jstr(any_complete ? "CORE SURVIVOR" : "CORE INCOMPLETE RETAINED"));
            report.set("allowances", allowances);
            *excluded_through = allowance - 1;
            return report;
        }
    }
    report.set("excluded_through", jlong(maximum));
    report.set("first_not_excluded", jnull());
    report.set("first_status", jstr("ALL EXCLUDED"));
    report.set("allowances", allowances);
    *excluded_through = maximum;
    return report;
}
}  // namespace

Bulk::Bulk(const js::Value& parent, std::shared_ptr<LimitMap> shared) : limits(std::move(shared)) {
    Q current = fr_of(parent.at("tally").at("credit")) * scale;
    require_v(current.is_integer() && current > incumbent, "invalid frozen 6080 credit");
    incumbent = current;
    refresh_slots();
}

void Bulk::refresh_slots() {
    bulk_slots.clear();
    for (const auto& kv : *limits) bulk_slots.insert({std::get<0>(kv.first), std::get<1>(kv.first)});
}

NewLow Bulk::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    bool ok = (long)degrees.size() == NEAR && edges >= 0 && wedges >= 0 && triangles >= 0;
    for (long d : degrees) ok = ok && d >= 0;
    require_v(ok, "invalid bulk exclusion key");
    auto it = limits->find({edges, wedges, degrees});
    if (triangles <= (it == limits->end() ? -1 : it->second)) return {false, std::nullopt};
    return Hereditary::admissible_degree(edges, wedges, triangles, degrees, histogram);
}

std::optional<Witness> Bulk::witness(long edges, long wedges, long triangles) {
    if (!bulk_slots.count({edges, wedges})) return Hereditary::witness(edges, wedges, triangles);
    std::optional<long> floor = slot_floor(edges, wedges);
    if (floor && *floor > triangles) return std::nullopt;
    return admitted_witness(edges, wedges, triangles);
}

std::string thresholds_assemble(const std::string& output, bool replay) {
    js::Value parent = thresholds_load_parent();
    js::Value stage = replay ? checked("thresholds-6091/stage-1") : js::Value::null();
    require_v(!replay || eq_str(stage.at("status"), "LOCAL PASS"), "no staged 6091 replay eligible");
    auto limits = std::make_shared<LimitMap>();
    Bulk census(parent, limits);
    js::Value profiles_json = js::Value::array();
    for (const TypedProfile& profile : thresholds_targets(census, parent)) {
        long excluded = -1;
        js::Value result = threshold(census, profile, &excluded);
        profiles_json.push(result);
        if (excluded >= 0) (*limits)[{profile.row[0], profile.row[1], profile.degrees}] = excluded;
    }
    {
        js::Value saved = js::Value::object();
        saved.set("source", jlong(6096));
        saved.set("request", jlong(6091));
        saved.set("profiles", profiles_json);
        save_result(output, "thresholds.json", saved);
    }
    census.refresh_slots();
    Bulk audit(parent, limits);
    js::Value incumbent = scan(audit, audit.incumbent);
    require_v(js::equal(incumbent.at("slots"), parent.at("coverage").at("equal").at("slots")), "old price slot count changed");
    const js::Value& old = parent.at("global");
    if (!incumbent.at("ties").arr.empty()) {
        require_v(!replay, "the incumbent was not excluded on replay");
        js::Value saved = js::Value::object();
        saved.set("source", jlong(6096));
        saved.set("request", jlong(6091));
        saved.set("profiles", profiles_json);
        saved.set("incumbent_scan", incumbent);
        saved.set("new_density_interval", parent.at("new_density_interval"));
        saved.set("status", jstr("INCUMBENT PRICE RETAINED"));
        save_result(output, "result.json", saved);
        return "D4 BULK SELECTION: INCUMBENT RETAINED; " + std::to_string(incumbent.at("ties").arr.size()) + " profiles";
    }
    Q old_cap = fr_of(old.at("assembly").at("L"));
    Q a22 = max_a22(old);
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22, "no frozen a23 headroom");
    js::Value tally = reprice(census, old_cap - a22);
    js::Value coverage = all_prices(audit, tally);
    require_v(fr_of(tally.at("price_ceiling")) == fr_of(parent.at("tally").at("price_ceiling")) &&
                  js::equal(coverage.at("slots_under_headroom"), parent.at("coverage").at("slots_under_headroom")),
              "old pricing domain changed");
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "sealed 6080 assembly changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= cap && cap < old_cap,
              "a22 caps changed or no strict cap gain");
    Arb before = density(old_cap), after = density(cap);
    std::vector<std::string> old_interval = decimal_bracket(before, 30), interval = decimal_bracket(after, 30), gain = decimal_bracket(before - after, 45);
    require_v(js::equal(dbracket_json(old_interval), parent.at("new_density_interval")), "sealed 6080 outward interval changed");
    std::string status = gain_gate_status(gain, "GAIN GATE UNRESOLVED");
    js::Value report = js::Value::object();
    report.set("source", jlong(6096));
    report.set("request", jlong(6091));
    report.set("profiles", profiles_json);
    report.set("incumbent_scan", incumbent);
    report.set("tally", tally);
    report.set("coverage", coverage);
    report.set("global", evaluation_json(nw));
    report.set("old_density_interval", dbracket_json(old_interval));
    report.set("new_density_interval", dbracket_json(interval));
    report.set("gain_interval", dbracket_json(gain));
    report.set("remaining_a23_only_density_headroom", dbj(after - density(a22), 30));
    if (replay) {
        require_v(status == "LOCAL PASS" && same_without_status(stage, report), "staged bulk thresholds or repricing changed");
        const std::string child = util::join(output, "original-6080");
        util::mkdir_new(child);
        rank_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, std::string("residual-5555/") + THRESH_SEALED + "/result.json")),
                  "immutable 6080 chain did not reproduce");
        status = "PASS";
    }
    save_result(output, "result.json", with_status(report, status.c_str()));
    return std::string("D4 BULK ") + (replay ? "REPLAY" : "SELECTION") + ": " + status + " < " + nw.strict_15dp + "; " + std::to_string(coverage.at("equal").at("ties").arr.size()) +
           " exact-price profiles";
}

// ---------------------------------------------------------------- price_incidence.py
namespace {
const Forced& forced_counts(long gap, const std::vector<long>& degrees) {
    static std::map<std::pair<long, std::vector<long>>, Forced> cache;
    auto key = std::make_pair(gap, degrees);
    auto hit = cache.find(key);
    if (hit != cache.end()) return hit->second;
    const size_t size = degrees.size();
    Forced out;
    js::Value j = js::Value::object();
    if (degrees[0] + degrees[1] > gap + 1) {
        j.set("reason", jstr("impossible two-deleted count"));
        j.set("pair_required", jlong(degrees[0] + degrees[1] - gap));
        out.has_reason = true;
        out.reason = "impossible two-deleted count";
        out.json = j;
        return cache[key] = out;
    }
    if (degrees[0] + degrees[1] <= gap) {
        j.set("reason", jnull());
        j.set("forced_edges", jlong(0));
        j.set("forced_triangles", jlong(0));
        out.json = j;
        return cache[key] = out;
    }
    std::vector<unsigned long> neighbors(size, 0);
    std::vector<Edge> pairs;
    for (size_t first = 0; first < size; first++)
        for (size_t second = first + 1; second < size; second++) {
            if (degrees[first] + degrees[second] <= gap) break;
            neighbors[first] |= 1UL << second;
            neighbors[second] |= 1UL << first;
            pairs.push_back({(int)first, (int)second});
        }
    for (size_t vertex = 0; vertex < size; vertex++)
        if (popcount(neighbors[vertex]) > degrees[vertex]) {
            j.set("reason", jstr("forced degree exceeds full degree"));
            j.set("vertex", jlong((long)vertex));
            j.set("degree", jlong(degrees[vertex]));
            j.set("required_neighbors", jlong(popcount(neighbors[vertex])));
            j.set("forced_edges", jlong((long)pairs.size()));
            out.has_reason = true;
            out.reason = "forced degree exceeds full degree";
            out.json = j;
            return cache[key] = out;
        }
    long incidence = 0;
    for (const Edge& e : pairs) incidence += popcount(neighbors[(size_t)e.first] & neighbors[(size_t)e.second]);
    require_v(incidence % 3 == 0, "invalid forced triangle count");
    j.set("reason", jnull());
    j.set("forced_edges", jlong((long)pairs.size()));
    j.set("forced_triangles", jlong(incidence / 3));
    out.forced_triangles = incidence / 3;
    out.json = j;
    return cache[key] = out;
}
}  // namespace

const Forced& forced_graph(long edges, long deleted_floor, const std::vector<long>& degrees) {
    const long size = (long)degrees.size();
    bool ok = size >= 2 && 0 <= deleted_floor && deleted_floor <= edges && edges <= comb(size, 2);
    if (ok) ok = 0 <= degrees.back() && degrees.back() <= degrees.front() && degrees.front() < size && std::is_sorted(degrees.begin(), degrees.end(), std::greater<long>());
    long sum = 0;
    for (long d : degrees) sum += d;
    require_v(ok && sum == 2 * edges, "invalid forced-pair input");
    return forced_counts(edges - deleted_floor, degrees);
}

namespace {
std::shared_ptr<LimitMap> shared_limits(const js::Value& parent) { return std::make_shared<LimitMap>(inherited_limits(parent)); }
}  // namespace

Incidence::Incidence(const js::Value& parent) : Bulk(parent, shared_limits(parent)) {
    pair_floor = rank_floors.at((size_t)(NEAR - 2));
    require_v(NEAR == 23 && pair_floor == floors.at(21) && floors.at(21) == 54, "sealed two-deleted rank floor changed");
}

NewLow Incidence::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    require_v(triangles >= 0 && (long)degrees.size() == NEAR, "invalid forced-pair allowance or width");
    const Forced& forced = forced_graph(edges, pair_floor, degrees);
    if (forced.has_reason || forced.forced_triangles > triangles) return {false, std::nullopt};
    return Bulk::admissible_degree(edges, wedges, triangles, degrees, histogram);
}

std::optional<Witness> Incidence::witness(long edges, long wedges, long triangles) {
    std::optional<long> floor = slot_floor(edges, wedges);
    if (floor && *floor > triangles) return std::nullopt;
    return admitted_witness(edges, wedges, triangles);
}

namespace {
const std::map<std::array<long, 4>, std::pair<long, long>> INCIDENCE_TARGETS = {{{69, 421, 30, 1058}, {14, 5}}, {{69, 415, 24, 1058}, {13, 15}}};
const char* SMALL_SEALED = "thresholds-6091/review-1";

js::Value audit_targets(Incidence& census, const js::Value& parent) {
    js::Value old = checked("small-6116/stage-1");
    checked("small-6116/controls-1", "job.json");
    require_v(int_eq(old.at("source"), 6123) && int_eq(old.at("request"), 6116) && eq_str(old.at("status"), "NO STRICT GAIN") && js::equal(old.at("global"), parent.at("global")) &&
                  js::equal(old.at("credit"), parent.at("tally").at("credit")) && old.at("frontiers").arr.size() == 1 && !truthy(old.at("frontiers").arr[0].at("unknown")),
              "missing exact 6135 source");
    std::vector<TypedProfile> survivors = typed_profiles(census, old.at("remaining_profiles"), census.incumbent);
    {
        std::set<std::array<long, 4>> rows, want;
        for (const auto& s : survivors) rows.insert(s.row);
        for (const auto& kv : INCIDENCE_TARGETS) want.insert(kv.first);
        require_v(survivors.size() == INCIDENCE_TARGETS.size() && rows == want, "wrong 6135 survivors");
    }
    const js::Value& old_checks = old.at("frontiers").arr[0].at("profiles");
    js::Value targets = js::Value::array();
    for (const TypedProfile& shape : survivors) {
        const long edges = shape.row[0], triangles = shape.row[2];
        const js::Value* check = nullptr;
        size_t matches = 0;
        for (const js::Value& item : old_checks.arr) {
            auto r = py_longs(item.at("row"));
            auto d = py_longs(item.at("degrees"));
            std::vector<long> row(shape.row.begin(), shape.row.end());
            if (r && d && *r == row && *d == shape.degrees) {
                check = &item;
                matches++;
            }
        }
        require_v(matches == 1, "not exactly one old check");
        const js::Value& retained = check->at("allowances").arr.back().at("retained");
        require_v(retained.arr.size() == 1, "not exactly one retained subcase");
        const js::Value& subcase = retained.arr[0];
        require_v(int_eq(check->at("first_not_excluded"), triangles) && !truthy(subcase.at("incomplete")), "incomplete old core projection");
        const js::Value& sig = subcase.at("signature");
        const long internal = (long)sig.at(0).as_i64(), low_triangles = (long)sig.at(1).as_i64();
        std::vector<long> high, low, costs = longs_of(sig.at(2));
        long low_sum = 0;
        for (long d : shape.degrees) {
            if (d >= 4) high.push_back(d);
            else {
                low.push_back(d);
                low_sum += d;
            }
        }
        const long crosses = low_sum - 2 * internal, core_edges = edges - low_sum + internal;
        long last_zero = 0;
        for (size_t i = 0; i < costs.size(); i++)
            if (costs[i] == 0) last_zero = (long)i;
        const long core_alpha = INDEPENDENCE - last_zero;
        const long core_triangles = triangles - low_triangles;
        require_v(int_eq(subcase.at("crosses"), crosses) && int_eq(subcase.at("core_edges"), core_edges) && int_eq(subcase.at("core_alpha"), core_alpha) &&
                      int_eq(subcase.at("core_triangle_allowance"), core_triangles),
                  "old core budget changed");
        const CoreDegrees& data = core_degrees(high, crosses, (long)low.size());
        const auto target = INCIDENCE_TARGETS.at(shape.row);
        const long eights = target.first, count = target.second, high_demand = eights - 1;
        long eight_count = 0;
        for (long d : high) eight_count += d == 8 ? 1 : 0;
        require_v(data.allocations.has_value() && int_eq(subcase.at("passing_allocations"), (long long)data.allocations->size()) && (long)data.allocations->size() == count &&
                      eight_count == eights && *std::max_element(high.begin(), high.end()) == 8 && 54 - edges + 8 + 8 == 1,
                  "incorrect high lift scope");
        js::Value rejected = js::Value::array();
        for (const std::vector<long>& core : *data.allocations) {
            CoreBudget cb = core_budget(census.table, core, core_edges, core_alpha, core_triangles);
            const long top = *std::max_element(core.begin(), core.end());
            require_v(cb.passes && top <= 8 && 8 < high_demand, "old allocation or forced high edge demand failed");
            js::Value r = js::Value::object();
            r.set("core_degrees", jl(core));
            r.set("maximum_core_degree", jlong(top));
            r.set("mandatory_high_neighbors", jlong(high_demand));
            rejected.push(r);
        }
        js::Value t = typed_json(shape);
        t.set("old_signature", sig);
        t.set("high_degree_eights", jlong(eights));
        t.set("crosses", jlong(crosses));
        t.set("core_nodes", jlong(data.nodes));
        t.set("incompatible_allocations", rejected);
        targets.push(t);
    }
    std::vector<TypedProfile> old_frontier = typed_profiles(census, parent.at("coverage").at("equal").at("ties"), census.incumbent);
    js::Value previous = js::Value::array();
    bool all_exceed = true;
    for (const TypedProfile& shape : old_frontier) {
        const Forced& forced = forced_graph(shape.row[0], census.pair_floor, shape.degrees);
        previous.push(merge(typed_json(shape), forced.json));
        all_exceed = all_exceed && forced.reason == "forced degree exceeds full degree";
    }
    require_v(previous.arr.size() == 7 && all_exceed, "old exact-price profiles are not all cleared by the pair gate");
    js::Value out = js::Value::object();
    out.set("source", jlong(6135));
    out.set("f21", jlong(census.pair_floor));
    out.set("targets", targets);
    out.set("all_seven", previous);
    return out;
}
}  // namespace

std::string incidence_assemble(const std::string& output, bool replay) {
    js::Value parent = small_load_parent();
    js::Value stage = replay ? checked("incidence-6144/stage-1") : js::Value::null();
    require_v(!replay || eq_str(stage.at("status"), "LOCAL PASS"), "no improving resumed stage");
    Incidence census(parent), audit(parent);
    js::Value proof = audit_targets(census, parent);
    save_result(output, "targets.json", proof);
    js::Value incumbent = scan(audit, audit.incumbent);
    require_v(js::equal(incumbent.at("slots"), parent.at("coverage").at("equal").at("slots")) && int_eq(incumbent.at("slots"), 1041) && incumbent.at("ties").arr.empty(),
              "a 6123 price survivor remains or its coverage changed");
    const js::Value& old = parent.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L"));
    Q a22 = max_a22(old);
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22, "missing frozen a23 headroom");
    js::Value tally = reprice(census, old_cap - a22);
    Q limit = fr_of(tally.at("price_ceiling")) * census.scale;
    require_v(limit.is_integer() && fr_of(tally.at("price_ceiling")) == fr_of(parent.at("tally").at("price_ceiling")), "old ceiling changed");
    const bool at_ceiling = tally.at("minimizing_relaxed_profile").is_null();
    require_v(!at_ceiling || fr_of(tally.at("credit")) == fr_of(tally.at("price_ceiling")), "lost a pricing witness below the ceiling");
    js::Value coverage = at_ceiling ? ceiling_coverage(audit, tally, limit) : all_prices(audit, tally);
    require_v(js::equal(coverage.at("slots_under_headroom"), parent.at("coverage").at("slots_under_headroom")), "original slot count changed");
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "sealed 6123 assembly changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= cap && cap < old_cap && (!at_ceiling || cap == a22),
              "global price did not reduce with both a22 unchanged");
    Arb before = density(old_cap), after = density(cap);
    std::vector<std::string> old_interval = decimal_bracket(before, 30), interval = decimal_bracket(after, 30), gain = decimal_bracket(before - after, 45);
    require_v(js::equal(dbracket_json(old_interval), parent.at("new_density_interval")) && Q::parse(gain[0]) > Q(0), "outward comparison did not reproduce");
    std::string status = gain_gate_status(gain, "UNRESOLVED GATE");
    js::Value report = js::Value::object();
    report.set("source", jlong(6123));
    report.set("request", jlong(6148));
    report.set("proof", proof);
    report.set("incumbent_scan", incumbent);
    report.set("tally", tally);
    report.set("coverage", coverage);
    report.set("global", evaluation_json(nw));
    report.set("at_frozen_a22_ceiling", jbool(at_ceiling));
    report.set("old_density_interval", dbracket_json(old_interval));
    report.set("new_density_interval", dbracket_json(interval));
    report.set("gain_interval", dbracket_json(gain));
    report.set("remaining_a23_only_density_headroom", cap == a22 ? zero_pair() : dbj(after - density(a22), 30));
    if (replay) {
        require_v(status == "LOCAL PASS" && same_without_status(stage, report), "staged incidence evidence or price changed");
        const std::string child = util::join(output, "original-6123");
        util::mkdir_new(child);
        thresholds_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, std::string("residual-5555/") + SMALL_SEALED + "/result.json")),
                  "immutable 6123 chain did not reproduce");
        status = "PASS";
    }
    save_result(output, "result.json", with_status(report, status.c_str()));
    return std::string("D4 INCIDENCE ") + (replay ? "REPLAY" : "SELECTION") + ": " + status + " < " + nw.strict_15dp + "; " +
           std::to_string(coverage.at("equal").is_null() ? 0 : coverage.at("equal").at("ties").arr.size()) + " exact-price ties";
}

// ---------------------------------------------------------------- price_cohort.py
namespace {
struct ClassFloor {
    long lower = 0;
    std::optional<long> best;
    long subset_floor = 0;
};
ClassFloor class_floor(long edges, const std::vector<long>& floors, long degree, long size) {
    const long n = (long)floors.size();
    require_v(1 <= size && size <= n && 0 <= degree && degree < n && 0 <= edges && edges <= comb(n, 2), "invalid class count inputs");
    const long numerator_scale = size * (size - 1);
    ClassFloor out;
    for (long count = 2; count <= size; count++) {
        const long floor = floors[(size_t)(n - count)];
        require_v(0 <= floor && floor <= comb(n - count, 2), "invalid sealed subset floor");
        const long needed = std::max(0L, floor - edges + count * degree);
        const long numerator = needed * numerator_scale, denominator = count * (count - 1);
        const long quotient = floor_div(numerator + denominator - 1, denominator);
        if (quotient > out.lower) {
            out.lower = quotient;
            out.best = count;
            out.subset_floor = needed;
        }
    }
    return out;
}

long class_triangles(long size, long lower) {
    require_v(1 <= size && 0 <= lower && lower <= comb(size, 2), "invalid internal triangle inputs");
    return std::max(0L, comb(size, 3) - std::max(0L, size - 2) * (comb(size, 2) - lower));
}

// Counter(degrees) in insertion order
std::vector<std::pair<long, long>> groups_of(const std::vector<long>& degrees) {
    std::vector<std::pair<long, long>> groups;
    for (long d : degrees) {
        auto it = std::find_if(groups.begin(), groups.end(), [d](const std::pair<long, long>& g) { return g.first == d; });
        if (it == groups.end()) groups.push_back({d, 1});
        else it->second++;
    }
    return groups;
}

}  // namespace

IncidenceBudget incidence_budget(long edges, const std::vector<long>& floors, const std::vector<long>& degrees) {
    const long size = (long)floors.size();
    require_v((long)degrees.size() == size, "cohort and rank size differ");
    const Forced& forced = forced_graph(edges, floors[(size_t)(size - 2)], degrees);
    IncidenceBudget out;
    js::Value j = js::Value::object();
    if (forced.has_reason) {
        j.set("reason", jstr("forced pair obstruction"));
        j.set("pair", forced.json);
        j.set("classes", js::Value::array());
        out.has_reason = true;
        out.json = j;
        return out;
    }
    auto groups = groups_of(degrees);
    const long gap = edges - floors[(size_t)(size - 2)];
    js::Value classes = js::Value::array();
    long forced_inside = 0, min_sum = 0, floor_sum = 0;
    bool has_deficit = false;
    std::vector<long> internal_floor, forced_within;
    std::vector<std::optional<long>> triangle_floors;
    for (const auto& g : groups) {
        const long degree = g.first, count = g.second;
        ClassFloor cf = class_floor(edges, floors, degree, count);
        long outside = 0;
        for (const auto& other : groups)
            if (other.first != degree && degree + other.first > gap) outside += other.second;
        require_v(outside <= degree, "forced incidence exceeds full degree");
        const long capacity = std::min({edges, comb(count, 2), floor_div(count * (degree - outside), 2)});
        const long within = 2 * degree > gap ? comb(count, 3) : 0;
        forced_inside += within;
        js::Value entry = js::Value::object();
        entry.set("degree", jlong(degree));
        entry.set("size", jlong(count));
        entry.set("subsets_checked", jlong(count - 1));
        entry.set("min_internal_edges", jlong(cf.lower));
        entry.set("critical_k", cf.best ? jlong(*cf.best) : jnull());
        entry.set("critical_subset_floor", jlong(cf.subset_floor));
        entry.set("forced_cross_degree", jlong(outside));
        entry.set("internal_edge_capacity", jlong(capacity));
        entry.set("forced_internal_triangles", jlong(within));
        has_deficit = has_deficit || cf.lower > capacity;
        std::optional<long> tf;
        if (cf.lower <= capacity) tf = class_triangles(count, cf.lower);
        entry.set("triangle_floor", tf ? jlong(*tf) : jnull());
        classes.push(entry);
        min_sum += cf.lower;
        forced_within.push_back(within);
        triangle_floors.push_back(tf);
        if (tf) floor_sum += *tf;
    }
    j.set("reason", jnull());
    if (has_deficit) {
        js::Value r = js::Value::object();
        r.set("reason", jstr("class edge capacity"));
        r.set("classes", classes);
        out.has_reason = true;
        out.json = r;
        return out;
    }
    if (min_sum > edges) {
        js::Value r = js::Value::object();
        r.set("reason", jstr("disjoint class edge budget"));
        r.set("classes", classes);
        out.has_reason = true;
        out.json = r;
        return out;
    }
    const long outside_triangles = forced.forced_triangles - forced_inside;
    bool partitioned = outside_triangles >= 0;
    for (size_t i = 0; i < groups.size(); i++) partitioned = partitioned && triangle_floors[i].has_value() && forced_within[i] <= *triangle_floors[i];
    require_v(partitioned, "forced triangles were not partitioned");
    j.set("classes", classes);
    j.set("forced_triangles_outside_classes", jlong(outside_triangles));
    j.set("triangle_floor", jlong(outside_triangles + floor_sum));
    out.json = j;
    out.triangle_floor = outside_triangles + floor_sum;
    return out;
}

Cohort::Cohort(const js::Value& parent, const js::Value& old) : Incidence(parent) {
    Q credit = fr_of(old.at("tally").at("credit")) * scale;
    require_v(credit.is_integer() && credit > incumbent && rank_floors.at(20) == 48, "invalid resumed cohort price or floor");
    incumbent = credit;
}

NewLow Cohort::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    NewLow base = Incidence::admissible_degree(edges, wedges, triangles, degrees, histogram);
    if (!base.first) return {false, std::nullopt};
    IncidenceBudget data = incidence_budget(edges, rank_floors, degrees);
    if (data.has_reason || data.triangle_floor > triangles) return {false, std::nullopt};
    return {true, base.second};
}

js::Value sealed_incidence() {
    js::Value author = checked("incidence-6144/review-1");
    js::Value stage = checked("incidence-6144/stage-1");
    checked("incidence-6144/controls-1", "job.json");
    require_v(eq_str(stage.at("status"), "LOCAL PASS") && js::equal(author, with_status(stage, "PASS")) && int_eq(author.at("source"), 6123) && author.at("coverage").at("strict").at("ties").arr.empty() &&
                  author.at("coverage").at("equal").at("ties").arr.size() == 6,
              "incidence result is not fully verified");
    return author;
}

std::string cohort_assemble(const std::string& output, bool replay) {
    js::Value parent = small_load_parent(), sealed = sealed_incidence();
    js::Value stage = replay ? checked("incidence-6144/cohort-stage-1") : js::Value::null();
    require_v(!replay || eq_str(stage.at("status"), "LOCAL PASS"), "no improving cohort stage");
    Cohort census(parent, sealed), audit(parent, sealed);
    js::Value anchors = js::Value::array();
    for (const TypedProfile& tie : typed_profiles(census, sealed.at("coverage").at("equal").at("ties"), census.incumbent)) {
        const long edges = tie.row[0];
        IncidenceBudget data = incidence_budget(edges, census.rank_floors, tie.degrees);
        const js::Value* nine = nullptr;
        size_t matches = 0;
        for (const js::Value& entry : data.json.at("classes").arr)
            if (int_eq(entry.at("degree"), 9)) {
                nine = &entry;
                matches++;
            }
        require_v(matches == 1, "not exactly one degree-nine class");
        const long size = (long)nine->at("size").as_i64();
        require_v(edges == 72 && size >= 11 && int_eq(nine->at("min_internal_edges"), comb(size, 2)) &&
                      nine->at("min_internal_edges").as_i64() > nine->at("internal_edge_capacity").as_i64(),
                  "nine-degree cohort failed to clear");
        js::Value a = typed_json(tie);
        a.set("cohort", *nine);
        anchors.push(a);
    }
    require_v(anchors.arr.size() == 6, "incomplete incidence tier");
    {
        js::Value saved = js::Value::object();
        saved.set("source", jlong(6173));
        saved.set("targets", anchors);
        save_result(output, "anchors.json", saved);
    }
    js::Value incumbent = scan(audit, audit.incumbent);
    require_v(js::equal(incumbent.at("slots"), sealed.at("coverage").at("equal").at("slots")) && int_eq(incumbent.at("slots"), 1292) && incumbent.at("ties").arr.empty(),
              "old cohort scope or incumbent changed");
    const js::Value& old = sealed.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L")), a22 = max_a22(old);
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22, "no old a23 reserve");
    js::Value tally = reprice(census, old_cap - a22);
    Q ceiling = fr_of(tally.at("price_ceiling")) * census.scale;
    require_v(ceiling.is_integer() && fr_of(tally.at("price_ceiling")) == fr_of(sealed.at("tally").at("price_ceiling")), "ceiling changed");
    const bool at_ceiling = tally.at("minimizing_relaxed_profile").is_null();
    require_v(!at_ceiling || fr_of(tally.at("credit")) == fr_of(tally.at("price_ceiling")), "missing witness below the ceiling");
    js::Value coverage = at_ceiling ? ceiling_coverage(audit, tally, ceiling) : all_prices(audit, tally);
    require_v(js::equal(coverage.at("slots_under_headroom"), sealed.at("coverage").at("slots_under_headroom")), "domain size changed");
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "verified 6173 assembly changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= cap && cap < old_cap && (!at_ceiling || cap == a22),
              "frozen a22 changed or no strict gain");
    Arb before = density(old_cap), after = density(cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), interval = decimal_bracket(after, 30), gain = decimal_bracket(before - after, 45);
    require_v(js::equal(dbracket_json(before_interval), sealed.at("new_density_interval")) && Q::parse(gain[0]) > Q(0), "wrong old or new outward interval");
    std::string status = gain_gate_status(gain, "UNRESOLVED GATE");
    js::Value binding = competitors_keys(nw, cap);
    js::Value report = js::Value::object();
    report.set("source", jlong(6173));
    report.set("request", jlong(6170));
    report.set("anchors", anchors);
    report.set("incumbent_scan", incumbent);
    report.set("tally", tally);
    report.set("coverage", coverage);
    report.set("global", evaluation_json(nw));
    report.set("binding", binding);
    report.set("at_frozen_a22_ceiling", jbool(at_ceiling));
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(interval));
    report.set("gain_interval", dbracket_json(gain));
    report.set("remaining_a23_only_density_headroom", cap == a22 ? zero_pair() : dbj(after - density(a22), 30));
    report.set("a22_minus_a23_L", jq(a22 - nw.M27_a23));
    if (replay) {
        require_v(status == "LOCAL PASS" && same_without_status(stage, report), "staged cohort or price changed");
        const std::string child = util::join(output, "original-6173");
        util::mkdir_new(child);
        incidence_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/incidence-6144/review-1/result.json")),
                  "immutable 6173 replay did not reproduce");
        status = "PASS";
    }
    save_result(output, "result.json", with_status(report, status.c_str()));
    return std::string("D4 COHORT ") + (replay ? "REPLAY" : "SELECTION") + ": " + status + " < " + nw.strict_15dp + "; binding " + join_names(binding);
}

// ---------------------------------------------------------------- price_pointwise.py
namespace {
struct DegreeFloor {
    long strongest = 0;
    std::optional<long> critical;
    long required_edges = 0;
};
DegreeFloor class_degree_floor(long edges, const std::vector<long>& floors, long degree, long count) {
    const long size = (long)floors.size();
    require_v(1 <= count && count <= size && 0 <= degree && degree < size && 0 <= edges && edges <= comb(size, 2), "invalid pointwise class inputs");
    DegreeFloor out;
    for (long subset = 2; subset <= count; subset++) {
        const long floor = floors[(size_t)(size - subset)];
        require_v(0 <= floor && floor <= comb(size - subset, 2), "invalid retained floor");
        const long minimum = floor - edges + subset * degree;
        const long needed = minimum - comb(subset - 1, 2);
        if (needed > 0 && count - subset + needed > out.strongest) {
            out.strongest = count - subset + needed;
            out.critical = subset;
            out.required_edges = minimum;
        }
    }
    return out;
}
}  // namespace

js::Value pointwise_classes(long edges, const std::vector<long>& floors, const std::vector<long>& degrees) {
    const long size = (long)floors.size();
    long sum = 0;
    bool ok = (long)degrees.size() == size && size >= 2;
    for (long d : degrees) {
        ok = ok && 0 <= d && d < size;
        sum += d;
    }
    require_v(ok && sum == 2 * edges, "invalid pointwise degree list");
    const long gap = edges - floors[(size_t)(size - 2)];
    auto groups = groups_of(degrees);
    js::Value records = js::Value::array();
    for (const auto& g : groups) {
        const long degree = g.first, count = g.second;
        DegreeFloor df = class_degree_floor(edges, floors, degree, count);
        long outside = 0;
        for (const auto& other : groups)
            if (degree != other.first && degree + other.first > gap) outside += other.second;
        const long capacity = std::min(count - 1, degree - outside);
        js::Value r = js::Value::object();
        r.set("degree", jlong(degree));
        r.set("size", jlong(count));
        r.set("subsets_checked", jlong(count - 1));
        r.set("critical_k", df.critical ? jlong(*df.critical) : jnull());
        r.set("critical_L", jlong(df.required_edges));
        r.set("internal_degree_floor", jlong(df.strongest));
        r.set("internal_degree_capacity", jlong(capacity));
        r.set("forced_cross_degree", jlong(outside));
        records.push(r);
    }
    return records;
}

Pointwise::Pointwise(const js::Value& parent, const js::Value& pair, const js::Value& old) : Cohort(parent, pair) {
    Q credit = fr_of(old.at("tally").at("credit")) * scale;
    require_v(credit.is_integer() && credit > incumbent, "invalid frozen cohort credit");
    incumbent = credit;
}

NewLow Pointwise::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    NewLow base = Cohort::admissible_degree(edges, wedges, triangles, degrees, histogram);
    if (!base.first) return {false, std::nullopt};
    js::Value records = pointwise_classes(edges, rank_floors, degrees);
    for (const js::Value& item : records.arr)
        if (item.at("internal_degree_floor").as_i64() > item.at("internal_degree_capacity").as_i64()) return {false, std::nullopt};
    return {true, base.second};
}

js::Value sealed_cohort() {
    js::Value actual = checked("incidence-6144/cohort-review-1");
    js::Value stage = checked("incidence-6144/cohort-stage-1");
    checked("incidence-6144/cohort-controls-1", "job.json");
    require_v(js::equal(actual, with_status(stage, "PASS")) && eq_str(stage.at("status"), "LOCAL PASS") && int_eq(actual.at("request"), 6170) &&
                  js::equal(actual.at("binding"), jstrs({"M27_a23"})) && actual.at("coverage").at("strict").at("ties").arr.empty() && actual.at("coverage").at("equal").at("ties").arr.size() == 1,
              "cohort result or controls not sealed");
    return actual;
}

std::string pointwise_assemble(const std::string& output, bool replay) {
    js::Value parent = small_load_parent(), pair = sealed_incidence(), sealed = sealed_cohort();
    js::Value stage = replay ? checked("incidence-6144/pointwise-stage-2") : js::Value::null();
    require_v(!replay || eq_str(stage.at("status"), "LOCAL PASS"), "no improving pointwise stage");
    Pointwise census(parent, pair, sealed), audit(parent, pair, sealed);
    std::vector<TypedProfile> anchors = typed_profiles(census, sealed.at("coverage").at("equal").at("ties"), census.incumbent);
    require_v(anchors.size() == 1, "not exactly one pointwise anchor");
    const TypedProfile& anchor = anchors[0];
    js::Value classes = pointwise_classes(anchor.row[0], census.rank_floors, anchor.degrees);
    const js::Value* eight = nullptr;
    size_t matches = 0;
    for (const js::Value& item : classes.arr)
        if (int_eq(item.at("degree"), 8)) {
            eight = &item;
            matches++;
        }
    require_v(matches == 1, "not exactly one degree-eight class");
    require_v(anchor.row == std::array<long, 4>{70, 418, 14, 1066} && int_eq(eight->at("size"), 13) && int_eq(eight->at("critical_k"), 3) && int_eq(eight->at("critical_L"), 2) &&
                  int_eq(eight->at("internal_degree_floor"), 11) && int_eq(eight->at("internal_degree_capacity"), 8),
              "old tie did not clear");
    js::Value proof = typed_json(anchor);
    proof.set("classes", classes);
    save_result(output, "target.json", proof);
    js::Value incumbent = scan(audit, audit.incumbent);
    require_v(js::equal(incumbent.at("slots"), sealed.at("coverage").at("equal").at("slots")) && int_eq(incumbent.at("slots"), 1474) && incumbent.at("ties").arr.empty(), "old scope changed");
    const js::Value& old = sealed.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L")), a22 = max_a22(old);
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22, "missing a23 reserve");
    js::Value tally = reprice(census, old_cap - a22);
    Q limit = fr_of(tally.at("price_ceiling")) * census.scale;
    require_v(limit.is_integer() && fr_of(tally.at("price_ceiling")) == fr_of(sealed.at("tally").at("price_ceiling")), "price ceiling changed");
    const bool at_ceiling = tally.at("minimizing_relaxed_profile").is_null();
    require_v(!at_ceiling || fr_of(tally.at("credit")) == fr_of(tally.at("price_ceiling")), "lost a priced witness");
    audit.visits = 0;
    js::Value coverage = at_ceiling ? ceiling_coverage(audit, tally, limit) : all_prices(audit, tally);
    require_v(js::equal(coverage.at("slots_under_headroom"), sealed.at("coverage").at("slots_under_headroom")), "original slot domain changed");
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "cohort global changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= cap && cap < old_cap && (!at_ceiling || cap == a22),
              "frozen a22 or strict cap changed");
    Arb before = density(old_cap), after = density(cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), interval = decimal_bracket(after, 30), gain = decimal_bracket(before - after, 45);
    require_v(js::equal(dbracket_json(before_interval), sealed.at("new_density_interval")) && Q::parse(gain[0]) > Q(0), "outward intervals changed");
    std::string status = gain_gate_status(gain, "UNRESOLVED GATE");
    js::Value binding = competitors_keys(nw, cap);
    js::Value report = js::Value::object();
    report.set("source_request", jlong(6170));
    report.set("request", jlong(6179));
    report.set("target", proof);
    report.set("incumbent_scan", incumbent);
    report.set("tally", tally);
    report.set("coverage", coverage);
    report.set("global", evaluation_json(nw));
    report.set("binding", binding);
    report.set("at_frozen_a22_ceiling", jbool(at_ceiling));
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(interval));
    report.set("gain_interval", dbracket_json(gain));
    report.set("remaining_a23_only_density_headroom", cap == a22 ? zero_pair() : dbj(after - density(a22), 30));
    report.set("a22_minus_a23_L", jq(a22 - nw.M27_a23));
    if (replay) {
        require_v(status == "LOCAL PASS" && same_without_status(stage, report), "staged pointwise price changed");
        const std::string child = util::join(output, "original-6170");
        util::mkdir_new(child);
        cohort_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/incidence-6144/cohort-review-1/result.json")),
                  "immutable 6170 replay did not reproduce");
        status = "PASS";
    }
    save_result(output, "result.json", with_status(report, status.c_str()));
    return std::string("D4 POINTWISE ") + (replay ? "REPLAY" : "SELECTION") + ": " + status + " < " + nw.strict_15dp + "; binding " + join_names(binding);
}

// ---------------------------------------------------------------- price_mixed.py
namespace {
const std::map<std::array<long, 4>, std::pair<long, long>> MIXED_ANCHORS = {{{69, 415, 37, 1071}, {60, 14}}, {{69, 392, 14, 1071}, {40, 20}}};

std::pair<long, long> directed_demand(long edges, long pair_floor, long triple_floor, long center, long neighbor, long count) {
    require_v(edges >= 0 && pair_floor >= 0 && triple_floor >= 0 && center >= 0 && neighbor >= 0 && count >= 1, "invalid mixed incidence data");
    const long forced = center + neighbor + pair_floor > edges ? count : 0;
    const long minimum = triple_floor - edges + center + 2 * neighbor;
    const long through = (count >= 2 && minimum > 1) ? count - 2 + (minimum - 1) : 0;
    return {std::max(forced, through), minimum};
}
}  // namespace

js::Value mixed_budget(long edges, const std::vector<long>& floors, const std::vector<long>& degrees) {
    require_v(degrees.size() == floors.size() && floors.size() >= 3, "wrong mixed degree width");
    const long n = (long)floors.size();
    const long pair_floor = floors[(size_t)(n - 2)], triple_floor = floors[(size_t)(n - 3)];
    js::Value classes = pointwise_classes(edges, floors, degrees);
    js::Value results = js::Value::array();
    for (size_t i = 0; i < classes.arr.size(); i++)
        for (size_t j = i + 1; j < classes.arr.size(); j++) {
            const js::Value& left = classes.arr[i];
            const js::Value& right = classes.arr[j];
            const long first = (long)left.at("degree").as_i64(), second = (long)right.at("degree").as_i64();
            const long first_size = (long)left.at("size").as_i64(), second_size = (long)right.at("size").as_i64();
            auto need_left = directed_demand(edges, pair_floor, triple_floor, first, second, second_size);
            auto need_right = directed_demand(edges, pair_floor, triple_floor, second, first, first_size);
            const long demand = std::max(first_size * need_left.first, second_size * need_right.first);
            const long capacity = std::min({edges, first_size * second_size, first_size * (first - (long)left.at("internal_degree_floor").as_i64()),
                                            second_size * (second - (long)right.at("internal_degree_floor").as_i64())});
            js::Value r = js::Value::object();
            r.set("degrees", jl({first, second}));
            r.set("sizes", jl({first_size, second_size}));
            r.set("directed_neighbors", jl({need_left.first, need_right.first}));
            r.set("triple_L", jl({need_left.second, need_right.second}));
            r.set("demand", jlong(demand));
            r.set("capacity", jlong(capacity));
            results.push(r);
        }
    return results;
}

js::Value sealed_pointwise() {
    js::Value actual = checked("incidence-6144/pointwise-review-1");
    js::Value stage = checked("incidence-6144/pointwise-stage-2");
    checked("incidence-6144/pointwise-controls-1", "job.json");
    require_v(eq_str(stage.at("status"), "LOCAL PASS") && js::equal(actual, with_status(stage, "PASS")) && int_eq(actual.at("request"), 6179) &&
                  js::equal(actual.at("binding"), jstrs({"M27_a23"})) && actual.at("coverage").at("strict").at("ties").arr.empty() &&
                  actual.at("coverage").at("equal").at("ties").arr.size() == MIXED_ANCHORS.size(),
              "pointwise proof not sealed");
    return actual;
}

Mixed::Mixed(const js::Value& parent, const js::Value& pair, const js::Value& cohort, const js::Value& old) : Pointwise(parent, pair, cohort) {
    Q credit = fr_of(old.at("tally").at("credit")) * scale;
    require_v(credit.is_integer() && credit > incumbent && rank_floors.at(20) == 48 && rank_floors.at(21) == 54, "invalid mixed price or immutable floors");
    incumbent = credit;
}

NewLow Mixed::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    NewLow base = Pointwise::admissible_degree(edges, wedges, triangles, degrees, histogram);
    if (!base.first) return {false, std::nullopt};
    js::Value data = mixed_budget(edges, rank_floors, degrees);
    for (const js::Value& item : data.arr)
        if (item.at("demand").as_i64() > item.at("capacity").as_i64()) return {false, std::nullopt};
    return {true, base.second};
}

std::string mixed_assemble(const std::string& output, bool replay) {
    js::Value parent = small_load_parent(), pair = sealed_incidence(), cohort = sealed_cohort(), sealed = sealed_pointwise();
    js::Value stage = replay ? checked("incidence-6144/mixed-stage-1") : js::Value::null();
    require_v(!replay || eq_str(stage.at("status"), "LOCAL PASS"), "no improving mixed stage");
    Mixed census(parent, pair, cohort, sealed), audit(parent, pair, cohort, sealed);
    js::Value anchors = js::Value::array();
    std::set<std::array<long, 4>> anchor_rows;
    for (const TypedProfile& tie : typed_profiles(census, sealed.at("coverage").at("equal").at("ties"), census.incumbent)) {
        js::Value data = mixed_budget(tie.row[0], census.rank_floors, tie.degrees);
        const js::Value* item = nullptr;
        size_t matches = 0;
        for (const js::Value& entry : data.arr)
            if (js::equal(entry.at("degrees"), jl({8, 7}))) {
                item = &entry;
                matches++;
            }
        require_v(matches == 1, "not exactly one (8, 7) mixed class");
        auto want = MIXED_ANCHORS.find(tie.row);
        if (want == MIXED_ANCHORS.end()) throw py::KeyError("anchor row");
        require_v(int_eq(item->at("demand"), want->second.first) && int_eq(item->at("capacity"), want->second.second) && item->at("demand").as_i64() > item->at("capacity").as_i64(),
                  "old mixed anchor did not clear");
        js::Value a = typed_json(tie);
        a.set("mixed", *item);
        anchors.push(a);
        anchor_rows.insert(tie.row);
    }
    {
        std::set<std::array<long, 4>> want;
        for (const auto& kv : MIXED_ANCHORS) want.insert(kv.first);
        require_v(anchor_rows == want, "lost a mixed anchor");
    }
    {
        js::Value saved = js::Value::object();
        saved.set("anchors", anchors);
        save_result(output, "anchors.json", saved);
    }
    js::Value incumbent = scan(audit, audit.incumbent);
    require_v(js::equal(incumbent.at("slots"), sealed.at("coverage").at("equal").at("slots")) && int_eq(incumbent.at("slots"), 1528) && incumbent.at("ties").arr.empty(), "old scope changed");
    const js::Value& old = sealed.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L")), a22 = max_a22(old);
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22, "missing frozen mixed reserve");
    js::Value tally = reprice(census, old_cap - a22);
    Q limit = fr_of(tally.at("price_ceiling")) * census.scale;
    require_v(limit.is_integer() && fr_of(tally.at("price_ceiling")) == fr_of(sealed.at("tally").at("price_ceiling")), "ceiling changed");
    const bool at_ceiling = tally.at("minimizing_relaxed_profile").is_null();
    require_v(!at_ceiling || fr_of(tally.at("credit")) == fr_of(tally.at("price_ceiling")), "missing priced witness");
    audit.visits = 0;
    js::Value coverage = at_ceiling ? ceiling_coverage(audit, tally, limit) : all_prices(audit, tally);
    require_v(js::equal(coverage.at("slots_under_headroom"), sealed.at("coverage").at("slots_under_headroom")), "domain size changed");
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "pointwise assembly changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= cap && cap < old_cap && (!at_ceiling || cap == a22),
              "frozen a22 or strict cap changed");
    Arb before = density(old_cap), after = density(cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), interval = decimal_bracket(after, 30), gain = decimal_bracket(before - after, 45);
    require_v(js::equal(dbracket_json(before_interval), sealed.at("new_density_interval")) && Q::parse(gain[0]) > Q(0), "mixed intervals changed");
    std::string status = gain_gate_status(gain, "UNRESOLVED GATE");
    js::Value binding = competitors_keys(nw, cap);
    js::Value report = js::Value::object();
    report.set("source_request", jlong(6179));
    report.set("request", jlong(6204));
    report.set("anchors", anchors);
    report.set("incumbent_scan", incumbent);
    report.set("tally", tally);
    report.set("coverage", coverage);
    report.set("global", evaluation_json(nw));
    report.set("binding", binding);
    report.set("at_frozen_a22_ceiling", jbool(at_ceiling));
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(interval));
    report.set("gain_interval", dbracket_json(gain));
    report.set("remaining_a23_only_density_headroom", cap == a22 ? zero_pair() : dbj(after - density(a22), 30));
    report.set("a22_minus_a23_L", jq(a22 - nw.M27_a23));
    if (replay) {
        require_v(status == "LOCAL PASS" && same_without_status(stage, report), "staged mixed price changed");
        const std::string child = util::join(output, "original-6179");
        util::mkdir_new(child);
        pointwise_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/incidence-6144/pointwise-review-1/result.json")),
                  "immutable 6179 replay did not reproduce");
        status = "PASS";
    }
    save_result(output, "result.json", with_status(report, status.c_str()));
    return std::string("D4 MIXED ") + (replay ? "REPLAY" : "SELECTION") + ": " + status + " < " + nw.strict_15dp + "; binding " + join_names(binding);
}

}  // namespace d4s::price
