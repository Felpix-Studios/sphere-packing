// Ports of schur/residual-5555/tags-5975/price_tags.py (subsets, extend, one_tag_orbits, color_three, two_tag_placements,
// two_tag_count, signature_for, checked_spectrum, Tags, price_slots, screen) and tags-5975/assemble_tags.py.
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

const Histogram NINE = {0, 0, 6, 3};
const Histogram TEN = {0, 1, 1, 8};

long subset_count(long size, long cap) {
    long total = 0;
    for (long width = 0; width <= cap; width++) total += (width <= size ? comb(size, width) : 0);
    return total;
}

Rows extend(const Rows& rows, const std::vector<int>& neighbors) {
    const unsigned long tag = 1UL << rows.size();
    Rows out;
    unsigned long last = 0;
    for (size_t vertex = 0; vertex < rows.size(); vertex++) {
        const bool linked = std::find(neighbors.begin(), neighbors.end(), (int)vertex) != neighbors.end();
        out.push_back(rows[vertex] | (linked ? tag : 0));
    }
    for (int vertex : neighbors) last += 1UL << vertex;
    out.push_back(last);
    return out;
}

// one_tag_orbits(cores): (sorted classes, visited)
std::pair<std::vector<Rows>, long> one_tag_orbits(const std::vector<Rows>& cores) {
    std::set<Rows> graphs;
    long visited = 0, expected = 0;
    for (const Rows& rows : cores) {
        std::vector<int> free;
        for (size_t vertex = 0; vertex < rows.size(); vertex++)
            if (popcount(rows[vertex]) < 3) free.push_back((int)vertex);
        expected += subset_count((long)free.size(), 2);
        for (const std::vector<int>& neighbors : subsets_up_to(free, 2)) {
            graphs.insert(graph_key(extend(rows, neighbors)));
            visited++;
        }
    }
    require_v(0 < (long)graphs.size() && (long)graphs.size() <= visited && visited == expected, "incomplete single tag census");
    return {std::vector<Rows>(graphs.begin(), graphs.end()), visited};
}

// color_three(rows, count): the capacity vectors
std::vector<std::vector<long>> color_three(const Rows& rows, long count) {
    std::vector<int> forced, free;
    for (size_t vertex = 0; vertex < rows.size(); vertex++) {
        if (popcount(rows[vertex]) == 3) forced.push_back((int)vertex);
        if (popcount(rows[vertex]) <= 2) free.push_back((int)vertex);
    }
    const long missing = count - (long)forced.size();
    std::vector<std::vector<long>> out;
    if (0 <= missing && missing <= (long)free.size())
        for (const std::vector<int>& extras : combos(free, (size_t)missing)) {
            std::vector<long> caps(rows.size(), 2);
            for (int v : forced) caps[(size_t)v] = 3;
            for (int v : extras) caps[(size_t)v] = 3;
            out.push_back(caps);
        }
    return out;
}

std::vector<Rows> two_tag_placements(const Rows& rows) {
    std::vector<int> free;
    for (size_t vertex = 0; vertex < rows.size(); vertex++)
        if (popcount(rows[vertex]) < 3) free.push_back((int)vertex);
    std::vector<Rows> out;
    for (const std::vector<int>& first : subsets_up_to(free, 1)) {
        Rows extended = extend(rows, first);
        std::vector<int> available;
        for (int vertex : free)
            if (popcount(extended[(size_t)vertex]) < 3) available.push_back(vertex);
        if (first.empty()) available.push_back((int)rows.size());
        for (const std::vector<int>& second : subsets_up_to(available, 2)) out.push_back(extend(extended, second));
    }
    return out;
}

long two_tag_count(const Rows& rows) {
    long single = 0, dbl = 0;
    for (unsigned long row : rows) {
        single += popcount(row) == 2 ? 1 : 0;
        dbl += popcount(row) <= 1 ? 1 : 0;
    }
    const long free = single + dbl;
    return subset_count(free + 1, 2) + (single ? single * subset_count(free - 1, 2) : 0) + dbl * subset_count(free, 2);
}

// signature_for(rows, caps, alpha): nullopt for None
std::optional<Signature> signature_for(const Rows& rows, const std::vector<long>& caps, long alpha) {
    std::vector<long> stubs;
    bool negative = false;
    for (size_t v = 0; v < rows.size(); v++) {
        stubs.push_back(caps[v] - popcount(rows[v]));
        negative = negative || stubs.back() < 0;
    }
    require_v(!negative, "placement exceeds a vertex cap");
    Costs costs;
    if (!independent_costs(rows, stubs, alpha, costs)) return std::nullopt;
    long edges = 0;
    for (unsigned long row : rows) edges += popcount(row);
    edges /= 2;
    long triple = 0;
    for (size_t first = 0; first < rows.size(); first++)
        for (size_t second = first + 1; second < rows.size(); second++)
            if (rows[first] & (1UL << second)) triple += popcount(rows[first] & rows[second]);
    return Signature{edges, triple / 3, costs};
}
}  // namespace

const TagSpectrum& checked_spectrum(const Histogram& histogram, long alpha) {
    static std::map<std::array<long, 5>, TagSpectrum> cache;
    const std::array<long, 5> ckey = {histogram[0], histogram[1], histogram[2], histogram[3], alpha};
    auto hit = cache.find(ckey);
    if (hit != cache.end()) return hit->second;
    require_v(histogram[0] >= 0 && histogram[1] >= 0 && histogram[2] >= 0 && histogram[3] >= 0 && alpha >= 0 && alpha <= NEAR, "invalid tagged histogram or independence cap");
    TagSpectrum out;
    if (histogram != NINE && histogram != TEN) {
        js::Value info = js::Value::object();
        info.set("status", jstr("UNSUPPORTED RETAINED"));
        info.set("histogram", jhist(histogram));
        out.info = info;
        return cache[ckey] = out;
    }
    const std::vector<Rows>& cores = checked_cores(8, 3);
    std::map<Signature, long> signatures;
    long placements = 0, expected = 0;
    js::Value info = js::Value::object();
    info.set("base_orbits", js::Value::integer((long long)cores.size()));
    info.set("histogram", jhist(histogram));
    if (histogram == NINE) {
        auto tagged = one_tag_orbits(cores);
        const long bound = (long)cores.size() * subset_count(8, 2);
        require_v(tagged.second <= bound, "single tag placement limit exceeded");
        for (const Rows& rows : tagged.first) {
            long forced = 0;
            for (unsigned long row : rows) forced += popcount(row) == 3 ? 1 : 0;
            if (forced <= 3) expected += comb(9 - forced, 3 - forced);
            for (const std::vector<long>& caps : color_three(rows, 3)) {
                placements++;
                auto signature = signature_for(rows, caps, alpha);
                if (signature) signatures[*signature]++;
            }
        }
        info.set("raw_placement_bound", js::Value::integer(bound));
        info.set("uncolored_placements", js::Value::integer(tagged.second));
        info.set("uncolored_orbits", js::Value::integer((long long)tagged.first.size()));
    } else {
        const long bound = (long)cores.size() * subset_count(8, 1) * subset_count(9, 2);
        for (const Rows& rows : cores) expected += two_tag_count(rows);
        require_v(expected <= bound, "two tag placement limit exceeded");
        std::vector<long> caps(8, 3);
        caps.push_back(1);
        caps.push_back(2);
        long mutual = 0;
        for (const Rows& rows : cores)
            for (const Rows& extended : two_tag_placements(rows)) {
                placements++;
                mutual += (extended.back() & (1UL << 8)) ? 1 : 0;
                auto signature = signature_for(extended, caps, alpha);
                if (signature) signatures[*signature]++;
            }
        long want = 0;
        for (const Rows& rows : cores) {
            long below = 0;
            for (unsigned long row : rows) below += popcount(row) < 3 ? 1 : 0;
            want += 1 + below;
        }
        require_v(mutual == want, "mutual tag edge coverage changed");
        info.set("raw_placement_bound", js::Value::integer(bound));
        info.set("mutual_tag_placements", js::Value::integer(mutual));
    }
    long independent = 0;
    for (const auto& kv : signatures) independent += kv.second;
    require_v(0 <= independent && independent <= placements && placements == expected && placements > 0, "incomplete tagged placement census");
    info.set("status", jstr("EXHAUSTIVE"));
    info.set("placements", js::Value::integer(placements));
    info.set("independence_feasible", js::Value::integer(independent));
    info.set("signatures", js::Value::integer((long long)signatures.size()));
    out.signatures = Counted(signatures.begin(), signatures.end());
    out.info = info;
    return cache[ckey] = out;
}

const std::map<AnchorKey, TagAnchor> TAG_ANCHORS = [] {
    std::map<AnchorKey, TagAnchor> m;
    std::vector<long> a(13, 9);
    a.push_back(6);
    for (int i = 0; i < 3; i++) a.push_back(3);
    for (int i = 0; i < 6; i++) a.push_back(2);
    m[{72, 498, a}] = {31, 1045, NINE};
    std::vector<long> b(13, 9);
    for (int i = 0; i < 8; i++) b.push_back(3);
    b.push_back(2);
    b.push_back(1);
    m[{72, 493, b}] = {26, 1045, TEN};
    return m;
}();

namespace {
bool is_tag_slot(long edges, long wedges) { return edges == 72 && (wedges == 498 || wedges == 493); }
Signature sig_of(const js::Value& v) {
    Costs costs;
    for (const js::Value& c : v.at(2).arr) costs.push_back((long)c.as_i64());
    return {(long)v.at(0).as_i64(), (long)v.at(1).as_i64(), costs};
}
}  // namespace

Tags::Tags() {
    sealed = checked("ties-5946/coord-replay");
    js::Value author = checked("ties-5946/review-1");
    js::Value stage = checked("ties-5946/stage-1");
    require_v(js::equal(sealed, author) && js::equal(author, with_status(stage, "PASS")) && eq_str(stage.at("status"), "LOCAL PASS") && int_eq(sealed.at("source"), 5943) &&
                  eq_str(sealed.at("global").at("strict_15dp"), "0.628071646192005"),
              "missing sealed 5971 baseline");
    Q credit = fr_of(sealed.at("tally").at("credit"));
    require_v(credit == Q::parse("77258374763066687") / Q::parse("10000000000000000000000") && fr_of(sealed.at("tally").at("old_credit")) * scale == incumbent &&
                  (credit * scale).is_integer(),
              "invalid exact 5971 credit");
    incumbent = credit * scale;
}

const js::Value& Tags::check_tags(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    const auto ckey = std::make_tuple(edges, wedges, triangles, degrees);
    auto hit = tags_cache_.find(ckey);
    if (hit != tags_cache_.end()) return hit->second;
    auto anchor = TAG_ANCHORS.find({edges, wedges, degrees});
    require_v(anchor != TAG_ANCHORS.end() && histogram == anchor->second.histogram && histogram == low_histogram(degrees) && (long)degrees.size() == NEAR && triangles >= 0,
              "wrong targeted profile");
    const TagSpectrum& spectrum = checked_spectrum(histogram, INDEPENDENCE);
    js::Value result = js::Value::object();
    if (!spectrum.signatures) {
        result.set("census", spectrum.info);
        result.set("survives", jbool(true));
        result.set("incomplete", jbool(true));
        result.set("core_checks", js::Value::array());
        return tags_cache_.emplace(ckey, result).first->second;
    }
    std::vector<long> high;
    long total_low = 0;
    for (long d : degrees) {
        if (d >= 4) high.push_back(d);
        else total_low += d;
    }
    js::Value checks = js::Value::array();
    long survivors = 0, incomplete = 0;
    for (const auto& item : *spectrum.signatures) {
        const Signature& signature = item.first;
        if (!feasible_for(*this, edges, wedges, triangles, histogram, signature)) continue;
        const long internal = std::get<0>(signature), low_triangles = std::get<1>(signature);
        const Costs& costs = std::get<2>(signature);
        const long crosses = total_low - 2 * internal;
        const long core_edges = edges - total_low + internal;
        long last_zero = 0;
        for (size_t i = 0; i < costs.size(); i++)
            if (costs[i] == 0) last_zero = (long)i;
        const long alpha = INDEPENDENCE - last_zero;
        const long allowance = triangles - low_triangles;
        const CoreDegrees& data = core_degrees(high, crosses, histogram[1] + histogram[2] + histogram[3]);
        js::Value record = js::Value::object();
        record.set("signature", jsig(signature));
        record.set("multiplicity", js::Value::integer(item.second));
        record.set("crosses", js::Value::integer(crosses));
        record.set("core_edges", js::Value::integer(core_edges));
        record.set("core_alpha", js::Value::integer(alpha));
        record.set("core_triangle_allowance", js::Value::integer(allowance));
        record.set("core_nodes", js::Value::integer(data.nodes));
        record.set("core_allocations", js::Value::null());
        record.set("passing_allocations", js::Value::null());
        if (!data.allocations) {
            incomplete++;
            survivors++;
        } else {
            std::map<std::string, long> failures;
            js::Value first = js::Value::null();
            long count = 0, failed = 0;
            std::optional<long> minimum;
            for (const std::vector<long>& remaining : *data.allocations) {
                CoreBudget cb = core_budget(table, remaining, core_edges, alpha, allowance);
                if (cb.triangle_floor && (!minimum || *cb.triangle_floor < *minimum)) minimum = cb.triangle_floor;
                if (cb.passes) {
                    count++;
                    if (first.is_null()) {
                        first = js::Value::array();
                        first.push(jl(remaining));
                        first.push(cb.bounds);
                    }
                } else {
                    failures[cb.reason]++;
                    failed++;
                }
            }
            require_v(count + failed == (long)data.allocations->size(), "incomplete core allocation checks");
            survivors += count ? 1 : 0;
            js::Value fj = js::Value::object();
            for (const auto& kv : failures) fj.set(kv.first, js::Value::integer(kv.second));
            record.set("core_allocations", js::Value::integer((long long)data.allocations->size()));
            record.set("passing_allocations", js::Value::integer(count));
            record.set("first_core", first);
            record.set("min_checked_triangle_floor", minimum ? js::Value::integer(*minimum) : js::Value::null());
            record.set("failures", fj);
        }
        checks.push(record);
    }
    result.set("census", spectrum.info);
    result.set("survives", jbool(survivors != 0));
    result.set("incomplete", jbool(incomplete != 0));
    result.set("prior_signature_count", js::Value::integer((long long)checks.arr.size()));
    result.set("core_checks", checks);
    result.set("surviving_signatures", js::Value::integer(survivors));
    return tags_cache_.emplace(ckey, result).first->second;
}

NewLow Tags::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    NewLow base = Ties::admissible_degree(edges, wedges, triangles, degrees, histogram);
    if (!base.first || !TAG_ANCHORS.count({edges, wedges, degrees})) return base;
    const js::Value& gate = check_tags(edges, wedges, triangles, degrees, histogram);
    if (!truthy(gate.at("survives"))) return {false, std::nullopt};
    for (const js::Value& record : gate.at("core_checks").arr)
        if (truthy(record.at("passing_allocations"))) return {true, sig_of(record.at("signature"))};
    require_v(truthy(gate.at("incomplete")), "accepted profile lacks a surviving or incomplete signature");
    return {true, std::nullopt};
}

std::optional<Witness> Tags::witness(long edges, long wedges, long triangles) {
    if (!is_tag_slot(edges, wedges)) return Ties::witness(edges, wedges, triangles);
    return admitted_witness(edges, wedges, triangles);
}

std::pair<long, js::Value> price_slots(Census& census, const Q& limit, const GateFn& gate) {
    std::vector<Census::RowItem> rows = sorted_rows(census, limit);
    require_v(!rows.empty() && unique_slots(rows), "invalid price slot coverage");
    js::Value passed = js::Value::array();
    std::set<AnchorKey> seen;
    for (const auto& r : rows) {
        const long edges = r.edges, wedges = r.wedges, lower = r.triangles;
        const long upper = census.allowed_triangle_max(edges, wedges, limit);
        auto sc = census.price(edges, wedges, upper);
        require_v(upper >= lower && sc.first <= limit, "invalid price-allowed triangle budget");
        eligible_degrees(census, edges, wedges, upper, [&](const std::vector<long>& degrees, const Histogram& histogram) {
            NewLow admits = gate(edges, wedges, upper, degrees, histogram);
            if (admits.first) {
                const AnchorKey key = {edges, wedges, degrees};
                require_v(!seen.count(key) && sc.first == limit, "duplicate or strictly cheaper survivor");
                seen.insert(key);
                js::Value item = js::Value::object();
                item.set("row", jrow(edges, wedges, upper, sc.second));
                item.set("degrees", jl(degrees));
                item.set("histogram", jhist(histogram));
                item.set("signature", jopt_sig(admits.second));
                passed.push(item);
            }
            return false;
        });
    }
    return {(long)rows.size(), passed};
}

js::Value tags_screen() {
    Tags census;
    auto gate = price_slots(census, census.incumbent, [&census](long e, long w, long t, const std::vector<long>& d, const Histogram& h) { return census.Ties::admissible_degree(e, w, t, d, h); });
    require_v(gate.first == 960, "5971 price slot count changed");
    std::set<AnchorKey> seen;
    long survivors = 0;
    js::Value profiles_json = js::Value::array();
    for (js::Value record : gate.second.arr) {
        const std::vector<js::Value>& row = record.at("row").arr;
        const long edges = row[0].as_i64(), wedges = row[1].as_i64(), triangles = row[2].as_i64(), ones = row[3].as_i64();
        std::vector<long> degrees;
        for (const js::Value& d : record.at("degrees").arr) degrees.push_back((long)d.as_i64());
        Histogram histogram{};
        for (size_t i = 0; i < 4; i++) histogram[i] = (long)record.at("histogram").arr[i].as_i64();
        const AnchorKey key = {edges, wedges, degrees};
        auto anchor = TAG_ANCHORS.find(key);
        require_v(anchor != TAG_ANCHORS.end() && anchor->second.triangles == triangles && anchor->second.ones == ones && anchor->second.histogram == histogram &&
                      record.at("signature").is_null(),
                  "unexpected frozen price profile");
        seen.insert(key);
        const js::Value& check = census.check_tags(edges, wedges, triangles, degrees, histogram);
        for (size_t i = 0; i < check.keys.size(); i++) record.set(check.keys[i], check.vals[i]);
        if (truthy(record.at("survives"))) survivors++;
        profiles_json.push(record);
    }
    std::set<AnchorKey> all;
    for (const auto& kv : TAG_ANCHORS) all.insert(kv.first);
    require_v(seen == all, "did not confirm both frozen ties");
    js::Value out = js::Value::object();
    out.set("status", jstr(survivors ? "SCOPED SURVIVOR" : "INCUMBENT PRICE EXCLUDED"));
    out.set("source", js::Value::integer(5971));
    out.set("exact_credit", jq(census.incumbent / census.scale));
    out.set("rows_tested", js::Value::integer(gate.first));
    out.set("profiles", profiles_json);
    out.set("survivors", js::Value::integer(survivors));
    out.set("search_nodes", js::Value::integer(census.visits));
    return out;
}

// ---------------------------------------------------------------- assemble_tags.py
std::string tags_assemble(const std::string& output, bool replay) {
    js::Value probe = checked("tags-5975/probe-1");
    require_v(eq_str(probe.at("status"), "INCUMBENT PRICE EXCLUDED") && int_eq(probe.at("survivors"), 0) && js::equal(tags_screen(), probe), "two exhaustive tag exclusions did not reproduce");
    Tags census;
    const js::Value& old = census.sealed.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L"));
    Q a22 = std::max(fr_of(old.at("M26")), fr_of(old.at("M27_a22")));
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22 && fr_of(probe.at("exact_credit")) * census.scale == census.incumbent, "invalid frozen cap or credit");
    js::Value tally = reprice(census, old_cap - a22);
    require_v(fr_of(tally.at("credit")) > fr_of(tally.at("old_credit")), "no strict graph price gain");
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "frozen assembly arithmetic changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& new_cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= new_cap && new_cap < old_cap,
              "a frozen a22 cap changed or no strict gain");
    Arb before = density(old_cap), after = density(new_cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), after_interval = decimal_bracket(after, 30), gain_interval = decimal_bracket(before - after, 30);
    require_v(js::equal(dbracket_json(before_interval), census.sealed.at("new_density_interval")) && Q::parse(gain_interval[0]) > Q(0) &&
                  Q::parse(after_interval[1]) < Q::parse(before_interval[0]),
              "strict outward gain did not pass");
    js::Value report = js::Value::object();
    report.set("source", js::Value::integer(5971));
    report.set("global", evaluation_json(nw));
    report.set("tally", tally);
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(after_interval));
    report.set("gain_interval", dbracket_json(gain_interval));
    report.set("remaining_a23_only_density_headroom", dbj(after - density(a22), 30));
    if (replay) {
        js::Value stage = checked("tags-5975/stage-1");
        require_v(eq_str(stage.at("status"), "LOCAL PASS") && same_without_status(stage, report), "staged price changed");
        const std::string child = util::join(output, "original-5971");
        util::mkdir_new(child);
        ties_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/ties-5946/coord-replay/result.json")),
                  "immutable original replay did not reproduce 5971");
    }
    save_result(output, "result.json", with_status(report, replay ? "PASS" : "LOCAL PASS"));
    return std::string("D4 TAGGED ") + (replay ? "REPLAY" : "SELECTION") + ": PASS < " + nw.strict_15dp;
}

}  // namespace d4s::price
