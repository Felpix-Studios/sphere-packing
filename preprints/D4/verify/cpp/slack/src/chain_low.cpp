// Ports of schur/residual-5555/reverse-5842/price_reverse.py (reverse_signatures, Reverse), three-5860/price_three.py
// (three_signatures, Three, eligible_degrees), up-to-eight-5866/price_wide.py (Wide, screen), eight-colors-5866/price_colors.py
// (spectrum, Colors, color_screen) and eight-colors-5866/assemble_colors.py (assemble).
#include <algorithm>
#include <cmath>

#include "chain.hpp"
#include "order_stat.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4s::price {

// ---------------------------------------------------------------- shared helpers
js::Value jsig(const Signature& s) {
    js::Value r = js::Value::array();
    r.push(js::Value::integer(std::get<0>(s)));
    r.push(js::Value::integer(std::get<1>(s)));
    r.push(jl(std::get<2>(s)));
    return r;
}
js::Value jopt_sig(const std::optional<Signature>& s) { return s ? jsig(*s) : js::Value::null(); }
js::Value jhist(const Histogram& h) { return jl({h[0], h[1], h[2], h[3]}); }
js::Value jlist(const std::vector<long>& v) { return jl(v); }
js::Value jcounted(const Counted& c) {
    js::Value r = js::Value::array();
    for (const auto& item : c) {
        js::Value pair = js::Value::array();
        pair.push(jsig(item.first));
        pair.push(js::Value::integer(item.second));
        r.push(pair);
    }
    return r;
}
js::Value jrow(long a, long b, long c, long d) { return jl({a, b, c, d}); }
js::Value jstrs(const std::vector<std::string>& v) {
    js::Value r = js::Value::array();
    for (const std::string& s : v) r.push(js::Value::str(s));
    return r;
}
js::Value jbool(bool b) { return js::Value::boolean(b); }
js::Value jstr(const std::string& s) { return js::Value::str(s); }

bool int_eq(const js::Value& v, long long x) {
    if (!(v.is_number() || v.is_bool())) return false;
    return js::equal(js::Value::integer(x), v);
}
bool truthy(const js::Value& v) {
    switch (v.k) {
        case js::Kind::Null: return false;
        case js::Kind::Bool: return v.b;
        case js::Kind::Int: return v.num != "0";
        case js::Kind::Float: return v.f != 0.0;
        case js::Kind::Str: return !v.s.empty();
        case js::Kind::Array: return !v.arr.empty();
        case js::Kind::Object: return !v.keys.empty();
    }
    return false;
}
std::optional<long> py_long(const js::Value& v) {
    if (v.is_int()) return (long)v.as_i64();
    if (v.is_bool()) return v.b ? 1 : 0;
    if (v.is_float()) {
        if (std::isfinite(v.f) && v.f == std::floor(v.f) && std::fabs(v.f) < 1e18) return (long)v.f;
        return std::nullopt;
    }
    return std::nullopt;
}
Q jq_of(const js::Value& v) { return fr_of(v); }

void sort_rows(std::vector<Census::RowItem>& rows) {
    std::sort(rows.begin(), rows.end(), [](const Census::RowItem& a, const Census::RowItem& b) {
        if (a.score != b.score) return a.score < b.score;
        return std::make_tuple(a.edges, a.wedges, a.triangles) < std::make_tuple(b.edges, b.wedges, b.triangles);
    });
}
std::vector<Census::RowItem> sorted_rows(Census& census, const Q& limit) {
    std::vector<Census::RowItem> rows = census.rows(limit);
    sort_rows(rows);
    return rows;
}
bool unique_slots(const std::vector<Census::RowItem>& rows) {
    std::set<std::pair<long, long>> slots;
    for (const auto& r : rows) slots.insert({r.edges, r.wedges});
    return slots.size() == rows.size();
}

std::vector<std::vector<int>> combos(const std::vector<int>& items, size_t width) {
    std::vector<std::vector<int>> out;
    std::vector<int> current;
    combinations(items, width, 0, current, out);
    return out;
}
std::vector<std::vector<int>> subsets_up_to(const std::vector<int>& items, long cap) {
    std::vector<std::vector<int>> out;
    for (long width = 0; width <= cap; width++) {
        auto part = combos(items, (size_t)width);
        out.insert(out.end(), part.begin(), part.end());
    }
    return out;
}
long triangles_of(const std::vector<unsigned long>& graph, const std::vector<Edge>& edges) {
    long total = 0;
    for (const Edge& e : edges) total += popcount(graph[(size_t)e.first] & graph[(size_t)e.second]);
    return total / 3;
}
bool feasible_for(const Census& census, long edges, long wedges, long triangles, const Histogram& histogram, const Signature& signature) {
    return feasible_signature(census.table, census.floors, NEAR, INDEPENDENCE, edges, triangles, wedges, census.degree_caps.at(edges).first, histogram, signature);
}

// ---------------------------------------------------------------- price_three.eligible_degrees
void eligible_degrees(Census& census, long edges, long wedges, long triangles, const DegreeBody& body) {
    std::vector<long> prefix = {0};
    for (long count = 1; count <= NEAR; count++) prefix.push_back(edges - census.floors.at(NEAR - count) + comb(count, 2));
    const long maximum = census.degree_caps.at(edges).first;
    const std::vector<long> budgets = {(NEAR - 3) * triangles, (NEAR - 2) * edges - 2 * wedges + 3 * triangles, 3 * triangles};
    profiles(maximum, 2 * edges, wedges, prefix, census.options(edges, triangles), budgets, [&census] { census.visit(); }, [&](const std::vector<long>& degrees) {
        const Histogram histogram = low_histogram(degrees);
        if (!census.old_low(edges, wedges, triangles, histogram[0], histogram[1], histogram[2])) return false;
        long sum = 0, wedge_sum = 0;
        Q reciprocal(0);
        for (long d : degrees) {
            sum += d;
            wedge_sum += comb(d, 2);
            reciprocal += Q(1, d + 1);
        }
        require_v((long)degrees.size() == NEAR && sum == 2 * edges && wedge_sum == wedges && reciprocal <= Q(INDEPENDENCE), "invalid price profile");
        return body(degrees, histogram);
    });
}

// ---------------------------------------------------------------- price_reverse.py
const std::optional<ReverseData>& reverse_signatures(long zeros, long ones, long twos, long threes, long alpha) {
    static std::map<std::array<long, 5>, std::optional<ReverseData>> cache;
    const std::array<long, 5> ckey = {zeros, ones, twos, threes, alpha};
    auto hit = cache.find(ckey);
    if (hit != cache.end()) return hit->second;
    require_v(zeros >= 0 && ones >= 0 && twos >= 0 && threes >= 0 && alpha >= 0, "invalid reversed histogram");
    if (twos > 6 || ones + threes > 2) return cache[ckey] = std::nullopt;
    if (zeros > alpha) return cache[ckey] = ReverseData{};
    std::vector<long> labels;
    for (long i = 0; i < ones; i++) labels.push_back(1);
    for (long i = 0; i < threes; i++) labels.push_back(3);
    const long size = twos + (long)labels.size();
    std::vector<long> caps((size_t)twos, 2);
    caps.insert(caps.end(), labels.begin(), labels.end());
    std::set<Signature> result;
    long reps = 0, attached = 0;
    for (const Orbit& orbit : orbits(twos).representatives) {
        bool over = false;
        for (unsigned long row : orbit.neighbors) over = over || popcount(row) > 2;
        if (over) continue;
        reps++;
        std::vector<int> unsaturated;
        for (size_t v = 0; v < orbit.neighbors.size(); v++)
            if (popcount(orbit.neighbors[v]) < 2) unsaturated.push_back((int)v);
        for (long mutual = 0; mutual < 1 + (labels.size() == 2 ? 1 : 0); mutual++) {
            std::vector<std::vector<std::vector<int>>> links;
            for (long cap : labels) links.push_back(subsets_up_to(unsaturated, cap - mutual));
            bool empty = false;
            for (const auto& l : links) empty = empty || l.empty();
            if (empty) continue;
            std::vector<size_t> index(links.size(), 0);
            do {
                std::vector<Edge> edges = orbit.edges;
                if (mutual) edges.push_back({(int)twos, (int)twos + 1});
                for (size_t i = 0; i < links.size(); i++)
                    for (int vertex : links[i][index[i]]) edges.push_back({vertex, (int)twos + (int)i});
                std::vector<unsigned long> graph = adjacency((int)size, edges);
                std::vector<long> stubs;
                bool negative = false;
                for (size_t v = 0; v < graph.size(); v++) {
                    stubs.push_back(caps[v] - popcount(graph[v]));
                    negative = negative || stubs.back() < 0;
                }
                if (negative) continue;
                attached++;
                Costs costs;
                if (independent_costs(graph, stubs, alpha - zeros, costs)) {
                    Costs full((size_t)zeros, 0);
                    full.insert(full.end(), costs.begin(), costs.end());
                    result.insert({(long)edges.size(), triangles_of(graph, edges), full});
                }
            } while (product_next(index, links));
        }
    }
    ReverseData data;
    data.signatures.assign(result.begin(), result.end());
    data.reps = reps;
    data.attached = attached;
    return cache[ckey] = data;
}

Reverse::Reverse() {
    frozen = checked("cubic-5824/review-1");
    require_v(eq_str(frozen.at("status"), "PASS") && int_eq(frozen.at("source"), 5831), "missing sealed cubic parent");
    Q price = fr_of(frozen.at("tally").at("credit")) * scale;
    require_v(price.is_integer() && price > incumbent, "invalid frozen cubic price");
    incumbent = price;
    forward_feasible = 0;
}

NewLow Reverse::new_low(long edges, long wedges, long triangles, const Histogram& histogram) {
    const std::array<long, 7> k = {edges, wedges, triangles, histogram[0], histogram[1], histogram[2], histogram[3]};
    auto it = reverse_cache_.find(k);
    if (it != reverse_cache_.end()) return it->second;
    NewLow base = Census::new_low(edges, wedges, triangles, histogram);
    NewLow r;
    if (!base.first) {
        r = {false, std::nullopt};
    } else {
        forward_feasible++;
        if (base.second) {
            r = {true, base.second};
        } else {
            const std::optional<ReverseData>& data = reverse_signatures(histogram[0], histogram[1], histogram[2], histogram[3], INDEPENDENCE);
            if (!data) {
                r = {true, std::nullopt};
            } else {
                r = {false, std::nullopt};
                for (const Signature& candidate : data->signatures)
                    if (feasible_for(*this, edges, wedges, triangles, histogram, candidate)) {
                        r = {true, candidate};
                        break;
                    }
            }
        }
    }
    reverse_cache_.emplace(k, r);
    return r;
}

// ---------------------------------------------------------------- price_three.py
const ThreeSpectrum& three_signatures(long core_size, long zeros, long alpha) {
    static std::map<std::array<long, 3>, ThreeSpectrum> cache;
    const std::array<long, 3> ckey = {core_size, zeros, alpha};
    auto hit = cache.find(ckey);
    if (hit != cache.end()) return hit->second;
    require_v(core_size >= 0 && zeros >= 0 && alpha >= 0 && core_size <= 5, "invalid three-tag size or independence");
    std::vector<long> caps((size_t)core_size, 3);
    for (int i = 0; i < 3; i++) caps.push_back(2);
    const long size = (long)caps.size();
    std::vector<Edge> tag_pairs;
    for (int a = 0; a < 3; a++)
        for (int b = a + 1; b < 3; b++) tag_pairs.push_back({a, b});
    std::vector<std::array<long, 2>> masks(1u << tag_pairs.size(), {0, 0});
    std::map<Signature, long> spectrum;
    const Orbits& reps = orbits(core_size);
    for (const Orbit& orbit : reps.representatives) {
        std::vector<int> free;
        for (size_t v = 0; v < orbit.neighbors.size(); v++)
            if (popcount(orbit.neighbors[v]) < 3) free.push_back((int)v);
        std::vector<std::vector<std::vector<int>>> subsets;
        for (long cap = 0; cap < 3; cap++) subsets.push_back(subsets_up_to(free, cap));
        for (size_t mask = 0; mask < masks.size(); mask++) {
            std::vector<Edge> tagged;
            for (size_t index = 0; index < tag_pairs.size(); index++)
                if (mask & (1u << index)) tagged.push_back({(int)core_size + tag_pairs[index].first, (int)core_size + tag_pairs[index].second});
            std::vector<std::vector<std::vector<int>>> pools;
            for (long vertex = core_size; vertex < size; vertex++) {
                long used = 0;
                for (const Edge& e : tagged) used += (e.first == vertex || e.second == vertex) ? 1 : 0;
                pools.push_back(subsets[(size_t)(2 - used)]);
            }
            std::vector<size_t> index(pools.size(), 0);
            do {
                std::vector<Edge> edges = orbit.edges;
                edges.insert(edges.end(), tagged.begin(), tagged.end());
                for (size_t i = 0; i < pools.size(); i++)
                    for (int vertex : pools[i][index[i]]) edges.push_back({vertex, (int)core_size + (int)i});
                std::vector<unsigned long> graph = adjacency((int)size, edges);
                std::vector<long> stubs;
                bool negative = false;
                for (size_t v = 0; v < graph.size(); v++) {
                    stubs.push_back(caps[v] - popcount(graph[v]));
                    negative = negative || stubs.back() < 0;
                }
                if (negative) continue;
                masks[mask][0]++;
                Costs costs;
                if (zeros > alpha || !independent_costs(graph, stubs, alpha - zeros, costs)) continue;
                masks[mask][1]++;
                Costs full((size_t)zeros, 0);
                full.insert(full.end(), costs.begin(), costs.end());
                spectrum[{(long)edges.size(), triangles_of(graph, edges), full}]++;
            } while (product_next(index, pools));
        }
    }
    long independent = 0, total = 0;
    for (const auto& m : masks) independent += m[1];
    for (const auto& kv : spectrum) total += kv.second;
    require_v(independent == total, "three-tag census counts differ");
    ThreeSpectrum out;
    out.spectrum.assign(spectrum.begin(), spectrum.end());
    out.representatives = (long)reps.representatives.size();
    out.masks = masks;
    return cache[ckey] = out;
}

bool covered(const Histogram& h) { return h[1] == 0 && h[2] == 3 && h[3] == 5; }

Three::Three() { require_v(js::equal(checked("cubic-5824/coord-replay"), frozen), "unconfirmed cubic incumbent"); }

Counted Three::remaining(long edges, long wedges, long triangles, const Histogram& histogram) {
    require_v(covered(histogram), "unsupported three-tag histogram");
    const ThreeSpectrum& data = three_signatures(histogram[3], histogram[0], INDEPENDENCE);
    Counted out;
    for (const auto& item : data.spectrum)
        if (feasible_for(*this, edges, wedges, triangles, histogram, item.first)) out.push_back(item);
    return out;
}

NewLow Three::new_low(long edges, long wedges, long triangles, const Histogram& histogram) {
    const std::array<long, 7> k = {edges, wedges, triangles, histogram[0], histogram[1], histogram[2], histogram[3]};
    auto it = three_cache_.find(k);
    if (it != three_cache_.end()) return it->second;
    NewLow base = Reverse::new_low(edges, wedges, triangles, histogram);
    NewLow r = base;
    if (base.first && covered(histogram)) {
        require_v(!base.second, "unexpected overlap with either older mask family");
        Counted rem = remaining(edges, wedges, triangles, histogram);
        r = rem.empty() ? NewLow{false, std::nullopt} : NewLow{true, rem[0].first};
    }
    three_cache_.emplace(k, r);
    return r;
}

// ---------------------------------------------------------------- price_wide.py
bool within_three(const Histogram& h) { return h[1] == 0 && h[2] == 3 && h[3] <= 5; }

Counted Wide::remaining_wide(long edges, long wedges, long triangles, const Histogram& histogram) {
    require_v(within_three(histogram), "unsupported three-tag histogram");
    const ThreeSpectrum& data = three_signatures(histogram[3], histogram[0], INDEPENDENCE);
    Counted out;
    for (const auto& item : data.spectrum)
        if (feasible_for(*this, edges, wedges, triangles, histogram, item.first)) out.push_back(item);
    return out;
}

NewLow Wide::new_low(long edges, long wedges, long triangles, const Histogram& histogram) {
    const std::array<long, 7> k = {edges, wedges, triangles, histogram[0], histogram[1], histogram[2], histogram[3]};
    auto it = wide_cache_.find(k);
    if (it != wide_cache_.end()) return it->second;
    NewLow base = Three::new_low(edges, wedges, triangles, histogram);
    NewLow r = base;
    if (base.first && within_three(histogram) && histogram[3] != 5) {
        Counted rem = remaining_wide(edges, wedges, triangles, histogram);
        r = rem.empty() ? NewLow{false, std::nullopt} : NewLow{true, rem[0].first};
    }
    wide_cache_.emplace(k, r);
    return r;
}

js::Value wide_screen() {
    Wide census;
    js::Value previous = checked("three-5860/probe-1");
    require_v(js::equal(previous, checked("three-5860/probe-review")) && eq_str(previous.at("status"), "SCOPED SURVIVOR") &&
                  jq_of(previous.at("exact_credit")) * census.scale == census.incumbent,
              "missing five-core checkpoint");
    js::Value expected = js::Value::array();
    for (const js::Value& record : previous.at("5854_profiles").arr) {
        if (!truthy(record.at("survives"))) continue;
        js::Value item = js::Value::array();
        item.push(record.at("row"));
        item.push(record.at("degrees"));
        item.push(record.at("low_histogram"));
        expected.push(item);
    }
    std::vector<Census::RowItem> rows = sorted_rows(census, census.incumbent);
    require_v(int_eq(previous.at("rows_total"), (long long)rows.size()) && int_eq(previous.at("rows_tested"), (long long)rows.size()) && !rows.empty() && unique_slots(rows),
              "invalid incumbent slot coverage");
    js::Value tested = js::Value::array(), checks = js::Value::array();
    long survivors = 0;
    for (const auto& r : rows) {
        const long edges = r.edges, wedges = r.wedges, lower = r.triangles;
        const long upper = census.allowed_triangle_max(edges, wedges, census.incumbent);
        auto sc = census.price(edges, wedges, upper);
        require_v(upper >= lower && sc.first <= census.incumbent, "invalid incumbent score");
        eligible_degrees(census, edges, wedges, upper, [&](const std::vector<long>& degrees, const Histogram& histogram) {
            if (!census.Three::new_low(edges, wedges, upper, histogram).first) return false;
            NewLow nl = census.new_low(edges, wedges, upper, histogram);
            js::Value item = js::Value::object();
            item.set("row", jrow(edges, wedges, upper, sc.second));
            item.set("degrees", jl(degrees));
            item.set("low_histogram", jhist(histogram));
            item.set("survives", jbool(nl.first));
            item.set("signature", jopt_sig(nl.second));
            item.set("covered", jbool(within_three(histogram)));
            if (within_three(histogram)) {
                const ThreeSpectrum& spectrum = three_signatures(histogram[3], histogram[0], INDEPENDENCE);
                item.set("internal_orbits", js::Value::integer(spectrum.representatives));
                item.set("unique_signatures", js::Value::integer((long long)spectrum.spectrum.size()));
                js::Value masks = js::Value::array();
                for (const auto& m : spectrum.masks) masks.push(jl({m[0], m[1]}));
                item.set("mask_counts", masks);
                item.set("passing_signatures", jcounted(census.remaining_wide(edges, wedges, upper, histogram)));
            }
            tested.push(item);
            js::Value check = js::Value::array();
            check.push(item.at("row"));
            check.push(item.at("degrees"));
            check.push(item.at("low_histogram"));
            checks.push(check);
            if (nl.first) survivors++;
            return false;
        });
    }
    require_v(js::equal(checks, expected), "failed to reproduce every five-core survivor before applying the extension");
    js::Value out = js::Value::object();
    out.set("status", jstr(survivors ? "SCOPED SURVIVOR" : "INCUMBENT PRICE EXCLUDED"));
    out.set("source", js::Value::integer(5854));
    out.set("exact_credit", jq(census.incumbent / census.scale));
    out.set("rows_tested", js::Value::integer((long long)rows.size()));
    out.set("search_nodes", js::Value::integer(census.visits));
    out.set("five_core_survivors", tested);
    out.set("survivors", js::Value::integer(survivors));
    return out;
}

// ---------------------------------------------------------------- price_colors.py
const Spectrum& color_spectrum(const Histogram& histogram, long alpha, long budget) {
    static std::map<std::array<long, 6>, Spectrum> cache;
    const std::array<long, 6> ckey = {histogram[0], histogram[1], histogram[2], histogram[3], alpha, budget};
    auto hit = cache.find(ckey);
    if (hit != cache.end()) return hit->second;
    require_v(histogram[0] >= 0 && histogram[1] >= 0 && histogram[2] >= 0 && histogram[3] >= 0 && alpha >= 0 && budget > 0, "invalid degree-colored census inputs");
    const long zeros = histogram[0];
    const long size = histogram[1] + histogram[2] + histogram[3];
    Spectrum out;
    if (size > 8) {
        js::Value info = js::Value::object();
        info.set("status", jstr("WIDTH RETAINED"));
        info.set("vertices", js::Value::integer(size));
        out.info = info;
        return cache[ckey] = out;
    }
    long degree = 1;
    for (long value = 2; value <= 3; value++)
        if (std::make_pair(histogram[(size_t)value], value) > std::make_pair(histogram[(size_t)degree], degree)) degree = value;
    const long core = std::min(histogram[(size_t)degree], 6L);
    std::vector<long> tags;
    for (long value = 1; value <= 3; value++)
        for (long i = 0; i < histogram[(size_t)value] - (value == degree ? core : 0); i++) tags.push_back(value);
    std::vector<long> caps((size_t)core, degree);
    caps.insert(caps.end(), tags.begin(), tags.end());
    std::vector<Edge> tag_pairs;
    for (int a = (int)core; a < size; a++)
        for (int b = a + 1; b < size; b++) tag_pairs.push_back({a, b});
    struct TagMask {
        std::vector<Edge> edges;
        std::vector<long> residual;
    };
    std::vector<TagMask> tag_masks;
    for (size_t mask = 0; mask < ((size_t)1 << tag_pairs.size()); mask++) {
        std::vector<Edge> edges;
        for (size_t index = 0; index < tag_pairs.size(); index++)
            if (mask & ((size_t)1 << index)) edges.push_back(tag_pairs[index]);
        std::vector<long> residual;
        bool ok = true;
        for (long vertex = core; vertex < size; vertex++) {
            long used = 0;
            for (const Edge& e : edges) used += (e.first == vertex || e.second == vertex) ? 1 : 0;
            residual.push_back(caps[(size_t)vertex] - used);
            ok = ok && residual.back() >= 0;
        }
        if (ok) tag_masks.push_back({edges, residual});
    }
    std::vector<const Orbit*> representatives;
    for (const Orbit& orbit : orbits(core).representatives) {
        bool fits = true;
        for (unsigned long row : orbit.neighbors) fits = fits && popcount(row) <= degree;
        if (fits) representatives.push_back(&orbit);
    }
    js::Value info = js::Value::object();
    info.set("vertices", js::Value::integer(size));
    info.set("core", jl({core, degree}));
    info.set("tag_caps", jl(tags));
    info.set("internal_orbits", js::Value::integer((long long)representatives.size()));
    info.set("legal_tag_masks", js::Value::integer((long long)tag_masks.size()));
    info.set("budget", js::Value::integer(budget));
    long candidates = 0;
    struct Plan {
        std::vector<Edge> edges;
        std::vector<std::vector<std::vector<int>>> pools;
    };
    std::vector<Plan> plans;
    for (const Orbit* orbit : representatives) {
        std::vector<int> free;
        for (size_t v = 0; v < orbit->neighbors.size(); v++)
            if (popcount(orbit->neighbors[v]) < degree) free.push_back((int)v);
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
            plan.edges = orbit->edges;
            plan.edges.insert(plan.edges.end(), tm.edges.begin(), tm.edges.end());
            plans.push_back(plan);
        }
    }
    std::map<Signature, long> result;
    long allowed = 0, independent = 0, visited = 0;
    for (const Plan& plan : plans) {
        bool empty = false;
        for (const auto& p : plan.pools) empty = empty || p.empty();
        if (empty) continue;
        std::vector<size_t> index(plan.pools.size(), 0);
        do {
            visited++;
            std::vector<Edge> edges = plan.edges;
            for (size_t i = 0; i < plan.pools.size(); i++)
                for (int vertex : plan.pools[i][index[i]]) edges.push_back({vertex, (int)core + (int)i});
            std::vector<unsigned long> graph = adjacency((int)size, edges);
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
            Costs full((size_t)zeros, 0);
            full.insert(full.end(), costs.begin(), costs.end());
            result[{(long)edges.size(), triangles_of(graph, edges), full}]++;
        } while (product_next(index, plan.pools));
    }
    long total = 0;
    for (const auto& kv : result) total += kv.second;
    require_v(visited == candidates && total == independent && independent <= allowed && allowed <= visited, "incomplete degree-colored census");
    info.set("status", jstr("EXHAUSTIVE"));
    info.set("raw_candidates", js::Value::integer(visited));
    info.set("attachments", js::Value::integer(allowed));
    info.set("independent", js::Value::integer(independent));
    info.set("signatures", js::Value::integer((long long)result.size()));
    out.signatures = Counted(result.begin(), result.end());
    out.info = info;
    return cache[ckey] = out;
}

std::pair<std::optional<Counted>, js::Value> Colors::color_remaining(long edges, long wedges, long triangles, const Histogram& histogram) {
    const Spectrum& s = color_spectrum(histogram, INDEPENDENCE);
    color_domains[histogram] = s.info;
    if (!s.signatures) return {std::nullopt, s.info};
    Counted out;
    for (const auto& item : *s.signatures)
        if (feasible_for(*this, edges, wedges, triangles, histogram, item.first)) out.push_back(item);
    return {out, s.info};
}

NewLow Colors::new_low(long edges, long wedges, long triangles, const Histogram& histogram) {
    const std::array<long, 7> k = {edges, wedges, triangles, histogram[0], histogram[1], histogram[2], histogram[3]};
    auto it = colors_cache_.find(k);
    if (it != colors_cache_.end()) return it->second;
    NewLow base = Wide::new_low(edges, wedges, triangles, histogram);
    NewLow r = base;
    if (base.first && !base.second) {
        auto rem = color_remaining(edges, wedges, triangles, histogram);
        if (!rem.first) r = {true, std::nullopt};
        else r = rem.first->empty() ? NewLow{false, std::nullopt} : NewLow{true, (*rem.first)[0].first};
    }
    colors_cache_.emplace(k, r);
    return r;
}

js::Value color_screen() {
    Colors census;
    js::Value stage = checked("up-to-eight-5866/stage-1");
    Q limit = fr_of(stage.at("tally").at("credit")) * census.scale;
    require_v(eq_str(stage.at("status"), "LOCAL PASS") && limit.is_integer() && limit > census.incumbent, "invalid staged price tier");
    const js::Value& selected = stage.at("tally").at("minimizing_relaxed_profile");
    std::vector<Census::RowItem> rows = sorted_rows(census, limit);
    require_v(!rows.empty() && unique_slots(rows), "invalid price rows");
    js::Value tested = js::Value::array();
    std::set<std::pair<std::array<long, 4>, std::vector<long>>> seen;
    for (const auto& r : rows) {
        const long edges = r.edges, wedges = r.wedges, lower = r.triangles;
        const long upper = census.allowed_triangle_max(edges, wedges, limit);
        auto sc = census.price(edges, wedges, upper);
        require_v(upper >= lower && sc.first <= limit, "invalid price-tier triangle maximum");
        eligible_degrees(census, edges, wedges, upper, [&](const std::vector<long>& degrees, const Histogram& histogram) {
            NewLow prior = census.Wide::new_low(edges, wedges, upper, histogram);
            if (!prior.first) return false;
            const std::array<long, 4> row = {edges, wedges, upper, sc.second};
            require_v(sc.first == limit && !seen.count({row, degrees}), "duplicated or cheaper stage survivor");
            seen.insert({row, degrees});
            NewLow nl = census.new_low(edges, wedges, upper, histogram);
            js::Value item = js::Value::object();
            item.set("row", jrow(edges, wedges, upper, sc.second));
            item.set("degrees", jl(degrees));
            item.set("histogram", jhist(histogram));
            item.set("survives", jbool(nl.first));
            item.set("signature", jopt_sig(nl.second));
            if (!prior.second) {
                auto rem = census.color_remaining(edges, wedges, upper, histogram);
                item.set("passing_signatures", rem.first ? jcounted(*rem.first) : js::Value::null());
                item.set("census", rem.second);
            }
            tested.push(item);
            return false;
        });
    }
    {
        // (tuple(selected["row"]), tuple(selected["degrees"])) in seen
        bool found = false;
        std::array<long, 4> row{};
        std::vector<long> degrees;
        bool ok = selected.at("row").arr.size() == 4;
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
        found = ok && seen.count({row, degrees});
        require_v(found, "lost the named stage profile");
    }
    long survivors = 0;
    for (const js::Value& item : tested.arr) survivors += item.at("survives").b ? 1 : 0;   // built above as booleans
    js::Value out = js::Value::object();
    out.set("status", jstr(survivors ? "SCOPED SURVIVOR" : "STAGE PRICE EXCLUDED"));
    out.set("rows_tested", js::Value::integer((long long)rows.size()));
    out.set("stage_credit", jq(limit / census.scale));
    out.set("profiles", tested);
    out.set("survivors", js::Value::integer(survivors));
    out.set("search_nodes", js::Value::integer(census.visits));
    return out;
}

// ---------------------------------------------------------------- assemble_colors.py
std::string colors_assemble(const std::string& output, bool replay) {
    js::Value first = checked("up-to-eight-5866/probe-2");
    js::Value second = checked("eight-colors-5866/probe-1");
    require_v(eq_str(first.at("status"), "INCUMBENT PRICE EXCLUDED") && eq_str(second.at("status"), "STAGE PRICE EXCLUDED") && int_eq(first.at("survivors"), 0) &&
                  int_eq(second.at("survivors"), 0) && js::equal(wide_screen(), first) && js::equal(color_screen(), second),
              "frozen tie screens did not reproduce");
    Colors census;
    const js::Value& old = census.frozen.at("global");
    js::Value wide = checked("up-to-eight-5866/stage-1");
    Q old_cap = fr_of(old.at("assembly").at("L")), intermediate_cap = fr_of(wide.at("global").at("assembly").at("L"));
    Q a22 = std::max(fr_of(old.at("M26")), fr_of(old.at("M27_a22")));
    require_v(eq_str(wide.at("status"), "LOCAL PASS") && old_cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > intermediate_cap && intermediate_cap > a22,
              "invalid incumbent and intermediate caps");
    js::Value tally = reprice(census, old_cap - a22);
    Q stage_credit = fr_of(second.at("stage_credit"));
    require_v(fr_of(tally.at("credit")) > stage_credit && stage_credit > fr_of(tally.at("old_credit")), "reprice did not clear both price tiers");
    Joint joint;
    Q credit22 = fr_of(old.at("credit22")), credit23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(credit22, credit23)), old) &&
                  js::equal(evaluation_json(joint.evaluate(credit22, credit23 + stage_credit - fr_of(tally.at("old_credit")))), wide.at("global")),
              "prior global arithmetic changed");
    Evaluation nw = joint.evaluate(credit22, credit23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    const Q& new_cap = nw.assembly.L;
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.credit22 == fr_of(old.at("credit22")) && a22 <= new_cap && new_cap < intermediate_cap,
              "a frozen competitor changed or no strict joint gain");
    Arb before = density(old_cap), after = density(new_cap), middle = density(intermediate_cap);
    std::vector<std::string> before_interval = decimal_bracket(before, 30), after_interval = decimal_bracket(after, 30);
    std::vector<std::string> gain_interval = decimal_bracket(before - after, 30), incremental = decimal_bracket(middle - after, 30);
    require_v(js::equal(dbracket_json(before_interval), census.frozen.at("new_density_interval")) && Q::parse(gain_interval[0]) > Q(0) && Q::parse(incremental[0]) > Q(0) &&
                  Q::parse(after_interval[1]) < Q::parse(before_interval[0]),
              "strict outward gain not verified");
    js::Value report = js::Value::object();
    report.set("source", js::Value::integer(5854));
    report.set("global", evaluation_json(nw));
    report.set("tally", tally);
    js::Value domains = js::Value::array();
    for (const auto& kv : census.color_domains) {
        js::Value pair = js::Value::array();
        pair.push(jhist(kv.first));
        pair.push(kv.second);
        domains.push(pair);
    }
    report.set("color_domains", domains);
    report.set("old_density_interval", dbracket_json(before_interval));
    report.set("new_density_interval", dbracket_json(after_interval));
    report.set("gain_interval", dbracket_json(gain_interval));
    report.set("gain_over_intermediate_interval", dbracket_json(incremental));
    report.set("remaining_a23_only_density_headroom", dbracket_json(decimal_bracket(after - density(a22), 30)));
    if (replay) {
        js::Value stage = checked("eight-colors-5866/stage-1");
        bool same = eq_str(stage.at("status"), "LOCAL PASS");
        size_t others = 0;
        for (size_t i = 0; i < stage.keys.size(); i++) {
            if (stage.keys[i] == "status") continue;
            others++;
            const js::Value* mine = report.get(stage.keys[i]);
            same = same && mine && js::equal(*mine, stage.vals[i]);
        }
        require_v(same && others == report.keys.size(), "color stage did not reproduce");
        const std::string child = util::join(output, "original-5854");
        util::mkdir_new(child);
        cubic_run(child, true, nullptr);
        require_v(util::read_file(util::join(child, "result.json")) == util::read_file(pjoin(paths().schur, "residual-5555/cubic-5824/coord-replay/result.json")),
                  "immutable original checker did not reproduce 5854");
    }
    js::Value out = report;
    out.set("status", jstr(replay ? "PASS" : "LOCAL PASS"));
    save_result(output, "result.json", out);
    return std::string("D4 COLOR ") + (replay ? "REPLAY" : "SELECTION") + ": PASS < " + nw.strict_15dp;
}

}  // namespace d4s::price
