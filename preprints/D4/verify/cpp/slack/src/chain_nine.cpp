// Ports of schur/residual-5555/nine-5904/price_nine.py (checked_cores, spectrum_nine, Nine, screen), nine-5904/assemble_nine.py,
// ties-5946/price_ties.py (tag_masks, link_choices, link_count, placements, four_four, core_degrees, core_budget, Ties, screen)
// and ties-5946/assemble_ties.py.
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
}  // namespace

// ---------------------------------------------------------------- price_nine.py
const std::vector<Rows>& checked_cores(long size, long degree) {
    static std::map<std::pair<long, long>, bool> done;
    const std::vector<Rows>& cores = core_graphs(size, degree);
    if (done.count({size, degree})) return cores;
    require_v(!cores.empty() && std::set<Rows>(cores.begin(), cores.end()).size() == cores.size(), "missing or duplicate core representatives");
    if (degree == 3 && (size == 7 || size == 8)) require_v((long)cores.size() == (size == 7 ? 150 : 424), "changed 5896 core count");
    for (const Rows& rows : cores) {
        bool ok = (long)rows.size() == size;
        for (size_t vertex = 0; ok && vertex < rows.size(); vertex++)
            ok = rows[vertex] < (1UL << size) && popcount(rows[vertex]) <= degree && !(rows[vertex] & (1UL << vertex));
        require_v(ok, "invalid core row width, degree, or diagonal");
        bool symmetric = true;
        for (long first = 0; first < size; first++)
            for (long second = first + 1; second < size; second++)
                symmetric = symmetric && (bool)(rows[(size_t)first] & (1UL << second)) == (bool)(rows[(size_t)second] & (1UL << first));
        require_v(symmetric, "asymmetric core row");
    }
    done[{size, degree}] = true;
    return cores;
}

const Spectrum& spectrum_nine(const Histogram& histogram, long alpha, long budget) {
    static std::map<std::array<long, 6>, Spectrum> cache;
    const std::array<long, 6> ckey = {histogram[0], histogram[1], histogram[2], histogram[3], alpha, budget};
    auto hit = cache.find(ckey);
    if (hit != cache.end()) return hit->second;
    require_v(histogram[0] >= 0 && histogram[1] >= 0 && histogram[2] >= 0 && histogram[3] >= 0 && alpha >= 0 && budget > 0, "invalid nine-active histogram or budget");
    const long size = histogram[1] + histogram[2] + histogram[3];
    Spectrum out;
    if (size != 9) {
        js::Value info = js::Value::object();
        info.set("status", jstr("WIDTH RETAINED"));
        info.set("vertices", js::Value::integer(size));
        out.info = info;
        return cache[ckey] = out;
    }
    const long zeros = histogram[0];
    long degree = 1;
    for (long value = 2; value <= 3; value++)
        if (std::make_pair(histogram[(size_t)value], value) > std::make_pair(histogram[(size_t)degree], degree)) degree = value;
    const long core = std::min(histogram[(size_t)degree], 8L);
    std::vector<long> tags;
    for (long value = 1; value <= 3; value++)
        for (long i = 0; i < histogram[(size_t)value] - (value == degree ? core : 0); i++) tags.push_back(value);
    std::vector<long> caps((size_t)core, degree);
    caps.insert(caps.end(), tags.begin(), tags.end());
    std::vector<Edge> tag_pairs;
    for (int a = (int)core; a < size; a++)
        for (int b = a + 1; b < size; b++) tag_pairs.push_back({a, b});
    struct TagMask {
        std::vector<unsigned long> tagged;
        std::vector<long> residual;
    };
    std::vector<TagMask> tag_masks;
    for (size_t mask = 0; mask < ((size_t)1 << tag_pairs.size()); mask++) {
        std::vector<unsigned long> tagged(tags.size(), 0);
        for (size_t index = 0; index < tag_pairs.size(); index++)
            if (mask & ((size_t)1 << index)) {
                tagged[(size_t)(tag_pairs[index].first - core)] |= 1UL << tag_pairs[index].second;
                tagged[(size_t)(tag_pairs[index].second - core)] |= 1UL << tag_pairs[index].first;
            }
        std::vector<long> residual;
        bool ok = true;
        for (size_t i = 0; i < tags.size(); i++) {
            residual.push_back(tags[i] - popcount(tagged[i]));
            ok = ok && residual.back() >= 0;
        }
        if (ok) tag_masks.push_back({tagged, residual});
    }
    const std::vector<Rows>& cores = checked_cores(core, degree);
    js::Value info = js::Value::object();
    info.set("vertices", js::Value::integer(size));
    info.set("core", jl({core, degree}));
    info.set("tag_caps", jl(tags));
    info.set("internal_orbits", js::Value::integer((long long)cores.size()));
    info.set("legal_tag_masks", js::Value::integer((long long)tag_masks.size()));
    info.set("budget", js::Value::integer(budget));
    long candidates = 0;
    struct Plan {
        Rows rows;
        std::vector<std::vector<std::vector<int>>> pools;
    };
    std::vector<Plan> plans;
    for (const Rows& rows : cores) {
        std::vector<int> free;
        for (size_t v = 0; v < rows.size(); v++)
            if (popcount(rows[v]) < degree) free.push_back((int)v);
        std::vector<std::vector<std::vector<int>>> subsets;
        for (long cap = 0; cap < 4; cap++) subsets.push_back(subsets_up_to(free, cap));
        for (const TagMask& tm : tag_masks) {
            Plan plan;
            long product = 1;
            for (long cap : tm.residual) {
                plan.pools.push_back(subsets[(size_t)cap]);
                product *= (long)subsets[(size_t)cap].size();
            }
            candidates += product;
            if (candidates > budget) {
                js::Value retained = info;
                retained.set("status", jstr("BUDGET RETAINED"));
                retained.set("raw_candidates_lower_bound", js::Value::integer(candidates));
                out.info = retained;
                return cache[ckey] = out;
            }
            plan.rows = rows;
            plan.rows.insert(plan.rows.end(), tm.tagged.begin(), tm.tagged.end());
            plans.push_back(plan);
        }
    }
    std::map<Signature, long> result;
    long allowed = 0, independent = 0, visited = 0;
    for (const Plan& plan : plans) {
        std::vector<size_t> index(plan.pools.size(), 0);
        do {
            visited++;
            std::vector<unsigned long> graph = plan.rows;
            for (size_t i = 0; i < plan.pools.size(); i++)
                for (int vertex : plan.pools[i][index[i]]) {
                    graph[(size_t)vertex] |= 1UL << (core + (long)i);
                    graph[(size_t)(core + (long)i)] |= 1UL << vertex;
                }
            std::vector<long> stubs;
            bool negative = false;
            for (size_t v = 0; v < graph.size(); v++) {
                stubs.push_back(caps[v] - popcount(graph[v]));
                negative = negative || stubs.back() < 0;
            }
            if (negative) continue;
            allowed++;
            Costs costs;
            if (zeros > alpha || !independent_costs(graph, stubs, alpha - zeros, costs)) continue;
            independent++;
            long edge_count = 0;
            for (unsigned long row : graph) edge_count += popcount(row);
            edge_count /= 2;
            long triple = 0;
            for (long first = 0; first < size; first++)
                for (long second = first + 1; second < size; second++)
                    if (graph[(size_t)first] & (1UL << second)) triple += popcount(graph[(size_t)first] & graph[(size_t)second]);
            Costs full((size_t)zeros, 0);
            full.insert(full.end(), costs.begin(), costs.end());
            result[{edge_count, triple / 3, full}]++;
        } while (product_next(index, plan.pools));
    }
    long total = 0;
    for (const auto& kv : result) total += kv.second;
    require_v(visited == candidates && total == independent && independent <= allowed && allowed <= visited, "incomplete nine-active census");
    info.set("status", jstr("EXHAUSTIVE"));
    info.set("raw_candidates", js::Value::integer(visited));
    info.set("attachments", js::Value::integer(allowed));
    info.set("independent", js::Value::integer(independent));
    info.set("signatures", js::Value::integer((long long)result.size()));
    out.signatures = Counted(result.begin(), result.end());
    out.info = info;
    return cache[ckey] = out;
}

Nine::Nine() {
    sealed = checked("eight-colors-5866/coord-replay");
    require_v(js::equal(sealed, checked("eight-colors-5866/review-1")) && eq_str(sealed.at("status"), "PASS") && int_eq(sealed.at("source"), 5854),
              "width-eight incumbent not independently reproduced");
    Q target = fr_of(sealed.at("tally").at("credit")) * scale;
    require_v(target.is_integer() && target > incumbent, "invalid width-eight price");
    incumbent = target;
}

std::pair<std::optional<Counted>, js::Value> Nine::nine_remaining(long edges, long wedges, long triangles, const Histogram& histogram) {
    const Spectrum& s = spectrum_nine(histogram, INDEPENDENCE);
    nine_domains[histogram] = s.info;
    if (!s.signatures) return {std::nullopt, s.info};
    Counted out;
    for (const auto& item : *s.signatures)
        if (feasible_for(*this, edges, wedges, triangles, histogram, item.first)) out.push_back(item);
    return {out, s.info};
}

NewLow Nine::new_low(long edges, long wedges, long triangles, const Histogram& histogram) {
    const std::array<long, 7> k = {edges, wedges, triangles, histogram[0], histogram[1], histogram[2], histogram[3]};
    auto it = nine_cache_.find(k);
    if (it != nine_cache_.end()) return it->second;
    NewLow base = Colors::new_low(edges, wedges, triangles, histogram);
    NewLow r = base;
    if (base.first && !base.second && histogram[1] + histogram[2] + histogram[3] >= 9) {
        auto rem = nine_remaining(edges, wedges, triangles, histogram);
        if (!rem.first) r = {true, std::nullopt};
        else r = rem.first->empty() ? NewLow{false, std::nullopt} : NewLow{true, (*rem.first)[0].first};
    }
    nine_cache_.emplace(k, r);
    return r;
}

js::Value nine_screen() {
    Nine census;
    const js::Value& selected = census.sealed.at("tally").at("minimizing_relaxed_profile");
    std::vector<Census::RowItem> rows = sorted_rows(census, census.incumbent);
    require_v(!rows.empty() && unique_slots(rows), "invalid price row coverage");
    js::Value tested = js::Value::array();
    std::set<std::pair<std::array<long, 4>, std::vector<long>>> seen;
    long survivors = 0;
    for (const auto& r : rows) {
        const long edges = r.edges, wedges = r.wedges, lower = r.triangles;
        const long upper = census.allowed_triangle_max(edges, wedges, census.incumbent);
        auto sc = census.price(edges, wedges, upper);
        require_v(upper >= lower && sc.first <= census.incumbent, "invalid old-price triangle maximum");
        eligible_degrees(census, edges, wedges, upper, [&](const std::vector<long>& degrees, const Histogram& histogram) {
            NewLow prior = census.Colors::new_low(edges, wedges, upper, histogram);
            if (!prior.first) return false;
            const std::array<long, 4> row = {edges, wedges, upper, sc.second};
            require_v(sc.first == census.incumbent && !seen.count({row, degrees}), "duplicate or cheaper incumbent profile");
            seen.insert({row, degrees});
            NewLow nl = census.new_low(edges, wedges, upper, histogram);
            js::Value item = js::Value::object();
            item.set("row", jrow(edges, wedges, upper, sc.second));
            item.set("degrees", jl(degrees));
            item.set("histogram", jhist(histogram));
            item.set("survives", jbool(nl.first));
            item.set("signature", jopt_sig(nl.second));
            if (!prior.second && histogram[1] + histogram[2] + histogram[3] >= 9) {
                auto rem = census.nine_remaining(edges, wedges, upper, histogram);
                item.set("passing_signatures", rem.first ? jcounted(*rem.first) : js::Value::null());
                item.set("census", rem.second);
            }
            tested.push(item);
            if (nl.first) survivors++;
            return false;
        });
    }
    {
        bool ok = selected.at("row").arr.size() == 4;
        std::array<long, 4> row{};
        std::vector<long> degrees;
        for (size_t i = 0; ok && i < 4; i++) {
            auto v = py_long(selected.at("row").arr[i]);
            ok = v.has_value();
            if (ok) row[i] = *v;
        }
        for (const js::Value& d : selected.at("degrees").arr) {
            auto v = py_long(d);
            ok = ok && v.has_value();
            if (v) degrees.push_back(*v);
        }
        require_v(ok && seen.count({row, degrees}), "lost the named width-eight profile");
    }
    js::Value out = js::Value::object();
    out.set("status", jstr(survivors ? "SCOPED SURVIVOR" : "INCUMBENT PRICE EXCLUDED"));
    out.set("source", js::Value::integer(5909));
    out.set("rows_tested", js::Value::integer((long long)rows.size()));
    out.set("exact_credit", jq(census.incumbent / census.scale));
    out.set("profiles", tested);
    out.set("survivors", js::Value::integer(survivors));
    out.set("search_nodes", js::Value::integer(census.visits));
    return out;
}

// ---------------------------------------------------------------- assemble_nine.py
std::string nine_assemble(const std::string& output, bool replay) {
    js::Value diagnosis = checked("nine-5904/probe-1");
    require_v(eq_str(diagnosis.at("status"), "INCUMBENT PRICE EXCLUDED") && int_eq(diagnosis.at("survivors"), 0) && js::equal(nine_screen(), diagnosis),
              "nine-active price screen did not reproduce");
    Nine census;
    const js::Value& old = census.sealed.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L"));
    Q a22 = std::max(fr_of(old.at("M26")), fr_of(old.at("M27_a22")));
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22 && fr_of(diagnosis.at("exact_credit")) * census.scale == census.incumbent,
              "invalid width-eight baseline or a23 reserve");
    js::Value tally = reprice(census, old_cap - a22);
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "sealed whole assembly did not reproduce");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& new_cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= new_cap && new_cap < old_cap,
              "frozen a22 competitor changed or no strict gain");
    Arb before = density(old_cap), after = density(new_cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), after_interval = decimal_bracket(after, 30), gain_interval = decimal_bracket(before - after, 30);
    require_v(js::equal(dbracket_json(before_interval), census.sealed.at("new_density_interval")) && Q::parse(gain_interval[0]) > Q(0) &&
                  Q::parse(after_interval[1]) < Q::parse(before_interval[0]),
              "no strict outward improvement at full passage");
    js::Value report = js::Value::object();
    report.set("source", js::Value::integer(5909));
    report.set("global", evaluation_json(nw));
    report.set("tally", tally);
    js::Value domains = js::Value::array();
    for (const auto& kv : census.nine_domains) {
        js::Value pair = js::Value::array();
        pair.push(jhist(kv.first));
        pair.push(kv.second);
        domains.push(pair);
    }
    report.set("nine_domains", domains);
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(after_interval));
    report.set("gain_interval", dbracket_json(gain_interval));
    report.set("remaining_a23_only_density_headroom", dbj(after - density(a22), 30));
    if (replay) {
        js::Value stage = checked("nine-5904/stage-1");
        require_v(eq_str(stage.at("status"), "LOCAL PASS") && same_without_status(stage, report), "nine-active reprice changed on replay");
        const std::string child = util::join(output, "original-5909");
        util::mkdir_new(child);
        colors_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/eight-colors-5866/coord-replay/result.json")),
                  "immutable width-eight replay did not reproduce 5909 byte-for-byte");
    }
    save_result(output, "result.json", with_status(report, replay ? "PASS" : "LOCAL PASS"));
    return std::string("D4 NINE-ACTIVE ") + (replay ? "REPLAY" : "SELECTION") + ": PASS < " + nw.strict_15dp;
}

// ---------------------------------------------------------------- price_ties.py
long floor_div(long a, long b) {
    long q = a / b;
    if ((a % b != 0) && ((a < 0) != (b < 0))) q--;
    return q;
}

namespace {
struct TagMask4 {
    std::vector<Edge> edges;
    std::vector<long> room;
};
std::vector<TagMask4> tag_masks4() {
    std::vector<Edge> pairs;
    for (int a = 0; a < 4; a++)
        for (int b = a + 1; b < 4; b++) pairs.push_back({a, b});
    std::vector<TagMask4> out;
    for (size_t mask = 0; mask < ((size_t)1 << pairs.size()); mask++) {
        std::vector<Edge> edges;
        for (size_t i = 0; i < pairs.size(); i++)
            if (mask & ((size_t)1 << i)) edges.push_back({pairs[i].first + 4, pairs[i].second + 4});
        std::vector<long> room;
        bool ok = true;
        for (int vertex = 4; vertex < 8; vertex++) {
            long used = 0;
            for (const Edge& e : edges) used += (e.first == vertex || e.second == vertex) ? 1 : 0;
            room.push_back(2 - used);
            ok = ok && room.back() >= 0;
        }
        if (ok) out.push_back({edges, room});
    }
    return out;
}

using Room = std::vector<long>;
using LinkChoice = std::pair<std::vector<int>, Room>;
const std::vector<LinkChoice>& link_choices(const Room& room, long cap) {
    static std::map<std::pair<Room, long>, std::vector<LinkChoice>> cache;
    auto key = std::make_pair(room, cap);
    auto hit = cache.find(key);
    if (hit != cache.end()) return hit->second;
    std::vector<int> free;
    for (size_t v = 0; v < room.size(); v++)
        if (room[v]) free.push_back((int)v);
    std::vector<LinkChoice> out;
    for (long width = 0; width <= cap; width++)
        for (const std::vector<int>& subset : combos(free, (size_t)width)) {
            Room next;
            for (size_t v = 0; v < room.size(); v++) next.push_back(room[v] - (std::find(subset.begin(), subset.end(), (int)v) != subset.end() ? 1 : 0));
            out.push_back({subset, next});
        }
    return cache[key] = out;
}

long link_count(const Room& room, const Room& tags, size_t from = 0) {
    static std::map<std::tuple<Room, Room, size_t>, long> cache;
    if (from >= tags.size()) return 1;
    auto key = std::make_tuple(room, tags, from);
    auto hit = cache.find(key);
    if (hit != cache.end()) return hit->second;
    long total = 0;
    for (const LinkChoice& choice : link_choices(room, tags[from])) total += link_count(choice.second, tags, from + 1);
    return cache[key] = total;
}

// placements(room, tags, index): calls f(links) for each placement in generator order
void placements(const Room& room, const Room& tags, size_t from, int index, std::vector<Edge>& prefix, const std::function<void(const std::vector<Edge>&)>& f) {
    if (from >= tags.size()) {
        f(prefix);
        return;
    }
    for (const LinkChoice& choice : link_choices(room, tags[from])) {
        const size_t before = prefix.size();
        for (int vertex : choice.first) prefix.push_back({vertex, index});
        placements(choice.second, tags, from + 1, index + 1, prefix, f);
        prefix.resize(before);
    }
}
}  // namespace

const FourFour& four_four(long budget) {
    static std::map<long, FourFour> cache;
    auto hit = cache.find(budget);
    if (hit != cache.end()) return hit->second;
    require_v(budget > 0, "invalid placement budget");
    const Orbits& internal = orbits(4);
    std::vector<TagMask4> tags = tag_masks4();
    struct Plan {
        std::vector<Edge> edges;
        Room residual, room;   // Python: (edges + tagged, 3 - degree per internal vertex, room of the tag vertices)
    };
    std::vector<Plan> plans;
    for (const Orbit& orbit : internal.representatives)
        for (const TagMask4& tm : tags) {
            Plan p;
            p.edges = orbit.edges;
            p.edges.insert(p.edges.end(), tm.edges.begin(), tm.edges.end());
            for (unsigned long row : orbit.neighbors) p.residual.push_back(3 - popcount(row));
            p.room = tm.room;
            plans.push_back(p);
        }
    // Python unpacks `_, room, residual in plans`: room is the second field (the internal residuals), residual the third
    long total = 0;
    for (const Plan& p : plans) total += link_count(p.residual, p.room);
    js::Value info = js::Value::object();
    info.set("orbits", js::Value::integer((long long)internal.representatives.size()));
    info.set("tag_masks", js::Value::integer((long long)tags.size()));
    info.set("placements", js::Value::integer(total));
    info.set("placement_budget", js::Value::integer(budget));
    FourFour out;
    if (total > budget) {
        info.set("status", jstr("BUDGET RETAINED"));
        out.info = info;
        return cache[budget] = out;
    }
    long visited = 0, independent = 0;
    std::set<Signature> result;
    std::map<Signature, long> counts;
    const std::vector<long> caps = {3, 3, 3, 3, 2, 2, 2, 2};
    for (const Plan& p : plans) {
        std::vector<Edge> prefix;
        placements(p.residual, p.room, 0, 4, prefix, [&](const std::vector<Edge>& links) {
            std::vector<Edge> edges = p.edges;
            edges.insert(edges.end(), links.begin(), links.end());
            visited++;
            std::vector<unsigned long> graph = adjacency(8, edges);
            std::vector<long> stubs;
            for (size_t v = 0; v < graph.size(); v++) {
                stubs.push_back(caps[v] - popcount(graph[v]));
                require_v(stubs.back() >= 0, "capacity recursion yielded negative stubs");
            }
            Costs costs;
            if (independent_costs(graph, stubs, INDEPENDENCE, costs)) {
                Signature s = {(long)edges.size(), triangles_of(graph, edges), costs};
                counts[s]++;
                independent++;
            }
        });
    }
    require_v(visited == total, "capacity placement count changed");
    info.set("status", jstr("EXHAUSTIVE"));
    info.set("signatures", js::Value::integer((long long)counts.size()));
    info.set("independence_feasible", js::Value::integer(independent));
    std::vector<Signature> sorted;
    for (const auto& kv : counts) sorted.push_back(kv.first);
    out.signatures = sorted;
    out.info = info;
    return cache[budget] = out;
}

const CoreDegrees& core_degrees(const std::vector<long>& high, long crosses, long active) {
    static std::map<std::tuple<std::vector<long>, long, long>, CoreDegrees> cache;
    auto key = std::make_tuple(high, crosses, active);
    auto hit = cache.find(key);
    if (hit != cache.end()) return hit->second;
    std::vector<long> sorted_high = high;
    std::sort(sorted_high.begin(), sorted_high.end(), std::greater<long>());
    bool ok = high == sorted_high && crosses >= 0 && active >= 0;
    for (long v : high) ok = ok && v >= 4;
    require_v(ok, "invalid core degree inputs");
    const size_t size = high.size();
    std::vector<long> caps;
    for (long v : high) caps.push_back(std::min(v, active));
    std::vector<long> suffix(size + 1, 0);
    for (size_t index = 0; index <= size; index++)
        for (size_t i = index; i < size; i++) suffix[index] += caps[i];
    std::set<std::vector<long>> lists;
    long nodes = 0;
    std::vector<long> values;
    std::function<bool(size_t, long, long)> walk = [&](size_t index, long remaining, long previous) -> bool {
        nodes++;
        if (nodes > CORE_NODE_CAP) return false;
        if (index == size) {
            if (remaining == 0) {
                std::vector<long> v = values;
                std::sort(v.begin(), v.end(), std::greater<long>());
                lists.insert(v);
            }
            return true;
        }
        long bound = std::max({0L, high[index] - ((long)size - 1), remaining - suffix[index + 1]});
        if (index && high[index] == high[index - 1]) bound = std::max(bound, previous);
        for (long used = bound; used <= std::min(remaining, caps[index]); used++) {
            values.push_back(high[index] - used);
            const bool good = walk(index + 1, remaining - used, used);
            values.pop_back();
            if (!good) return false;
        }
        return true;
    };
    CoreDegrees out;
    if (walk(0, crosses, 0)) out.allocations = std::vector<std::vector<long>>(lists.begin(), lists.end());
    out.nodes = nodes;
    return cache[key] = out;
}

CoreBudget core_budget(const sign::TriangleTable& table, const std::vector<long>& degrees, long edges, long alpha, long triangles) {
    const long size = (long)degrees.size();
    long degree_sum = 0;
    for (long d : degrees) degree_sum += d;
    require_v(degree_sum == 2 * edges, "core edge and degree totals changed");
    CoreBudget out;
    js::Value b = js::Value::object();
    if (alpha <= 1) {
        bool all_full = true;
        for (long d : degrees) all_full = all_full && d == size - 1;
        out.passes = alpha == 1 && all_full && triangles >= comb(size, 3);
        if (alpha) {
            out.triangle_floor = comb(size, 3);
            b.set("triangle_floor", js::Value::integer(comb(size, 3)));
        } else {
            b.set("triangle_floor", js::Value::null());
        }
        out.reason = "independence at most one";
        b.set("reason", jstr(out.reason));
        out.bounds = b;
        return out;
    }
    long wedges = 0;
    for (long d : degrees) wedges += comb(d, 2);
    long complement_sum = 0;
    for (long d : degrees) {
        const long c = size - 1 - d;
        complement_sum += comb(c, 2) - sign::balanced(c, alpha - 1, 2);
    }
    const long complement_max = floor_div(complement_sum, 3);
    const long triangle_sum = comb(size, 3) - (size - 2) * edges + wedges;
    const long floor = std::max({0L, triangle_sum - complement_max, floor_div(2 * wedges - (size - 2) * edges + 2, 3)});
    b.set("triangle_floor", js::Value::integer(floor));
    b.set("complement_triangle_cap", js::Value::integer(complement_max));
    b.set("triangle_sum", js::Value::integer(triangle_sum));
    out.triangle_floor = floor;
    if (floor > triangles) {
        out.passes = false;
        out.reason = "graph/complement triangle budget";
        b.set("reason", jstr(out.reason));
        out.bounds = b;
        return out;
    }
    std::map<long, std::pair<long, long>> options;
    for (const auto& t : table.options(size, alpha, edges, triangles)) options[t[0]] = {t[1], t[2]};
    for (long d : degrees)
        if (!options.count(d)) {
            out.passes = false;
            out.reason = "core vertex options";
            b.set("reason", jstr(out.reason));
            out.bounds = b;
            return out;
        }
    long deleted = 0, nonneighbor = 0, through = 0;
    for (long d : degrees) {
        deleted += options[d].first;
        nonneighbor += options[d].second;
        through += sign::balanced(d, alpha, 2);
    }
    out.passes = deleted <= (size - 3) * triangles && nonneighbor <= (size - 2) * edges - 2 * wedges + 3 * triangles && through <= 3 * triangles;
    out.reason = out.passes ? "survives" : "exact core vertex sums";
    b.set("reason", jstr(out.reason));
    out.bounds = b;
    return out;
}

const std::map<AnchorKey, std::pair<long, long>> TIE_ANCHORS = [] {
    std::map<AnchorKey, std::pair<long, long>> m;
    std::vector<long> a(14, 8);
    a.insert(a.end(), {6, 4, 4});
    for (int i = 0; i < 6; i++) a.push_back(2);
    m[{69, 425, a}] = {31, 1055};
    std::vector<long> b(14, 8);
    b.push_back(6);
    for (int i = 0; i < 4; i++) b.push_back(3);
    for (int i = 0; i < 4; i++) b.push_back(2);
    m[{69, 423, b}] = {29, 1055};
    return m;
}();

namespace {
bool is_tie_slot(long edges, long wedges) { return (edges == 69 && wedges == 425) || (edges == 69 && wedges == 423); }
Signature sig_of(const js::Value& v) {
    Costs costs;
    for (const js::Value& c : v.at(2).arr) costs.push_back((long)c.as_i64());
    return {(long)v.at(0).as_i64(), (long)v.at(1).as_i64(), costs};
}
}  // namespace

Ties::Ties() {
    parent = checked("nine-5904/review-1");
    js::Value staged = checked("nine-5904/stage-1");
    require_v(js::equal(parent, with_status(staged, "PASS")) && eq_str(staged.at("status"), "LOCAL PASS") && int_eq(parent.at("source"), 5909), "missing immutable 5943 receipt");
    Q credit = fr_of(parent.at("tally").at("credit")) * scale;
    require_v(credit.is_integer() && credit > incumbent, "invalid 5943 credit");
    incumbent = credit;
}

const js::Value& Ties::check_tie(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    const auto ckey = std::make_tuple(edges, wedges, triangles, degrees);
    auto hit = tie_cache_.find(ckey);
    if (hit != tie_cache_.end()) return hit->second;
    require_v(TIE_ANCHORS.count({edges, wedges, degrees}) && (long)degrees.size() == NEAR && histogram == low_histogram(degrees), "incorrect anchored degree profile");
    std::optional<std::vector<Signature>> signatures;
    js::Value info;
    if (histogram == Histogram{0, 0, 6, 0}) {
        const std::optional<ReverseData>& data = reverse_signatures(histogram[0], histogram[1], histogram[2], histogram[3], INDEPENDENCE);
        require_v(data.has_value(), "unsupported reverse histogram");
        signatures = data->signatures;
        info = js::Value::object();
        info.set("status", jstr("EXHAUSTIVE"));
        info.set("orbits", js::Value::integer(data->reps));
        info.set("placements", js::Value::integer(data->attached));
        info.set("signatures", js::Value::integer((long long)data->signatures.size()));
    } else {
        require_v(histogram == Histogram{0, 0, 4, 4}, "unsupported residual histogram");
        const FourFour& ff = four_four();
        signatures = ff.signatures;
        info = ff.info;
    }
    js::Value result = js::Value::object();
    if (!signatures) {
        result.set("census", info);
        result.set("survives", jbool(true));
        result.set("unsupported", jbool(true));
        return tie_cache_.emplace(ckey, result).first->second;
    }
    std::vector<long> high;
    long total_low = 0;
    for (long d : degrees) {
        if (d >= 4) high.push_back(d);
        else total_low += d;
    }
    js::Value survivors = js::Value::array(), analysed = js::Value::array();
    bool any_unsupported = false;
    for (const Signature& signature : *signatures) {
        if (!feasible_for(*this, edges, wedges, triangles, histogram, signature)) continue;
        const long internal = std::get<0>(signature), low_triangles = std::get<1>(signature);
        const Costs& costs = std::get<2>(signature);
        const long crosses = total_low - 2 * internal;
        const long core_edges = edges - total_low + internal;
        long last_zero = 0;
        for (size_t i = 0; i < costs.size(); i++)
            if (costs[i] == 0) last_zero = (long)i;
        const long core_alpha = INDEPENDENCE - last_zero;
        const CoreDegrees& data = core_degrees(high, crosses, histogram[1] + histogram[2] + histogram[3]);
        js::Value record = js::Value::object();
        record.set("signature", jsig(signature));
        record.set("crosses", js::Value::integer(crosses));
        record.set("core_edges", js::Value::integer(core_edges));
        record.set("core_alpha", js::Value::integer(core_alpha));
        record.set("core_triangle_allowance", js::Value::integer(triangles - low_triangles));
        record.set("core_nodes", js::Value::integer(data.nodes));
        js::Value alive = js::Value::null();
        bool have_alive = false;
        if (data.allocations) {
            std::optional<long> smallest;
            js::Value certificate = js::Value::null();
            for (const std::vector<long>& remaining : *data.allocations) {
                CoreBudget cb = core_budget(table, remaining, core_edges, core_alpha, triangles - low_triangles);
                if (cb.triangle_floor && (!smallest || *cb.triangle_floor < *smallest)) {
                    smallest = cb.triangle_floor;
                    certificate = cb.bounds;
                }
                if (cb.passes) {
                    alive = js::Value::array();
                    alive.push(jl(remaining));
                    alive.push(cb.bounds);
                    have_alive = true;
                    break;
                }
            }
            record.set("core_profiles", js::Value::integer((long long)data.allocations->size()));
            record.set("surviving_core", alive);
            record.set("min_checked_triangle_floor", smallest ? js::Value::integer(*smallest) : js::Value::null());
            record.set("best_floor_evidence", certificate);
        } else {
            record.set("core_profiles", js::Value::null());
        }
        if (!data.allocations || have_alive) {
            survivors.push(record);
            if (!data.allocations) any_unsupported = true;
        }
        analysed.push(record);
    }
    result.set("census", info);
    result.set("survives", jbool(!survivors.arr.empty()));
    result.set("unsupported", jbool(any_unsupported));
    result.set("prior_signature_count", js::Value::integer((long long)analysed.arr.size()));
    result.set("core_checks", analysed);
    result.set("surviving_signatures", js::Value::integer((long long)survivors.arr.size()));
    return tie_cache_.emplace(ckey, result).first->second;
}

NewLow Ties::admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) {
    NewLow base = new_low(edges, wedges, triangles, histogram);
    if (!base.first || !TIE_ANCHORS.count({edges, wedges, degrees})) return base;
    const js::Value& gate = check_tie(edges, wedges, triangles, degrees, histogram);
    if (!truthy(gate.at("survives"))) return {false, std::nullopt};
    if (const js::Value* checks = gate.get("core_checks"))
        for (const js::Value& nested : checks->arr) {
            const js::Value* alive = nested.get("surviving_core");
            if (alive && !alive->is_null()) return {true, sig_of(nested.at("signature"))};
        }
    require_v(truthy(gate.at("unsupported")), "core acceptance lacks a witness or retained incomplete case");
    return {true, std::nullopt};
}

std::optional<Witness> Ties::admitted_witness(long edges, long wedges, long triangles) {
    cases++;
    std::optional<Witness> found;
    eligible_degrees(*this, edges, wedges, triangles, [&](const std::vector<long>& degrees, const Histogram& histogram) {
        old_profiles++;
        NewLow r = admissible_degree(edges, wedges, triangles, degrees, histogram);
        if (!r.first) return false;
        oversized += r.second ? 0 : 1;
        found = make_witness(edges, wedges, triangles, degrees, histogram, r.second);
        return true;
    });
    return found;
}

std::optional<Witness> Ties::witness(long edges, long wedges, long triangles) {
    if (!is_tie_slot(edges, wedges)) return Nine::witness(edges, wedges, triangles);
    return admitted_witness(edges, wedges, triangles);
}

js::Value ties_screen() {
    Ties census;
    std::vector<Census::RowItem> rows = sorted_rows(census, census.incumbent);
    require_v(rows.size() == 928 && unique_slots(rows), "5943 scope or slot count changed");
    js::Value profiles_json = js::Value::array();
    std::set<AnchorKey> seen;
    long survivors = 0;
    for (const auto& r : rows) {
        const long edges = r.edges, wedges = r.wedges, lower = r.triangles;
        const long upper = census.allowed_triangle_max(edges, wedges, census.incumbent);
        auto sc = census.price(edges, wedges, upper);
        require_v(upper >= lower && sc.first <= census.incumbent, "invalid parent triangle allowance");
        eligible_degrees(census, edges, wedges, upper, [&](const std::vector<long>& degrees, const Histogram& histogram) {
            if (!census.Nine::new_low(edges, wedges, upper, histogram).first) return false;
            const AnchorKey key = {edges, wedges, degrees};
            auto anchor = TIE_ANCHORS.find(key);
            require_v(anchor != TIE_ANCHORS.end() && anchor->second == std::make_pair(upper, sc.second) && sc.first == census.incumbent && !seen.count(key),
                      "unexpected, duplicate or cheaper incumbent tie");
            seen.insert(key);
            js::Value item = js::Value::object();
            item.set("row", jrow(edges, wedges, upper, sc.second));
            item.set("degrees", jl(degrees));
            item.set("histogram", jhist(histogram));
            const js::Value& gate = census.check_tie(edges, wedges, upper, degrees, histogram);
            for (size_t i = 0; i < gate.keys.size(); i++) item.set(gate.keys[i], gate.vals[i]);
            if (truthy(item.at("survives"))) survivors++;
            profiles_json.push(item);
            return false;
        });
    }
    std::set<AnchorKey> all;
    for (const auto& kv : TIE_ANCHORS) all.insert(kv.first);
    require_v(seen == all, "did not confirm both frozen ties");
    js::Value out = js::Value::object();
    out.set("status", jstr(survivors ? "SCOPED SURVIVOR" : "INCUMBENT PRICE EXCLUDED"));
    out.set("source", js::Value::integer(5943));
    out.set("rows_tested", js::Value::integer((long long)rows.size()));
    out.set("exact_credit", jq(census.incumbent / census.scale));
    out.set("profiles", profiles_json);
    out.set("survivors", js::Value::integer(survivors));
    out.set("search_nodes", js::Value::integer(census.visits));
    return out;
}

// ---------------------------------------------------------------- assemble_ties.py
std::string ties_assemble(const std::string& output, bool replay) {
    js::Value probe = checked("ties-5946/probe-1");
    require_v(eq_str(probe.at("status"), "INCUMBENT PRICE EXCLUDED") && int_eq(probe.at("survivors"), 0) && js::equal(ties_screen(), probe), "both anchored ties did not reproduce");
    Ties census;
    const js::Value& old = census.parent.at("global");
    Q old_cap = fr_of(old.at("assembly").at("L"));
    Q a22 = std::max(fr_of(old.at("M26")), fr_of(old.at("M27_a22")));
    require_v(old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22 && fr_of(probe.at("exact_credit")) * census.scale == census.incumbent,
              "invalid sealed cap or credit");
    js::Value tally = reprice(census, old_cap - a22);
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old), "sealed assembly arithmetic changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& new_cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= new_cap && new_cap < old_cap,
              "a frozen a22 cap changed or no strict gain");
    Arb before = density(old_cap), after = density(new_cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), after_interval = decimal_bracket(after, 30), gain_interval = decimal_bracket(before - after, 30);
    require_v(js::equal(dbracket_json(before_interval), census.parent.at("new_density_interval")) && Q::parse(gain_interval[0]) > Q(0) &&
                  Q::parse(after_interval[1]) < Q::parse(before_interval[0]),
              "strict outward gain did not pass");
    js::Value report = js::Value::object();
    report.set("source", js::Value::integer(5943));
    report.set("global", evaluation_json(nw));
    report.set("tally", tally);
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(after_interval));
    report.set("gain_interval", dbracket_json(gain_interval));
    report.set("remaining_a23_only_density_headroom", dbj(after - density(a22), 30));
    if (replay) {
        js::Value stage = checked("ties-5946/stage-1");
        require_v(eq_str(stage.at("status"), "LOCAL PASS") && same_without_status(stage, report), "staged price changed");
        const std::string child = util::join(output, "original-5943");
        util::mkdir_new(child);
        nine_assemble(child, true);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/nine-5904/review-1/result.json")),
                  "immutable nine-active replay did not reproduce 5943");
    }
    save_result(output, "result.json", with_status(report, replay ? "PASS" : "LOCAL PASS"));
    return std::string("D4 TWO-TIE ") + (replay ? "REPLAY" : "SELECTION") + ": PASS < " + nw.strict_15dp;
}

}  // namespace d4s::price
