// Port of schur/residual-5555/cubic-5824/cubic_masks.py, test_incumbent.py and price_cubic.py.
#include "price_cubic.hpp"
#include "census.hpp"

#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <functional>
#include <map>
#include <set>

#include "order_stat.hpp"
#include "price_profiles.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4s::price {

long lcm_range(long n) {
    long l = 1;
    for (long k = 2; k <= n; k++) {
        long a = l, b = k;
        while (b) {
            long t = a % b;
            a = b;
            b = t;
        }
        l = l / a * k;
    }
    return l;
}


// ---------------------------------------------------------------- cubic_masks.py

std::vector<unsigned long> adjacency(int size, const std::vector<Edge>& edges) {
    std::vector<unsigned long> neighbors((size_t)size, 0);
    for (const Edge& e : edges) {
        neighbors[(size_t)e.first] |= 1UL << e.second;
        neighbors[(size_t)e.second] |= 1UL << e.first;
    }
    return neighbors;
}


const Orbits& orbits(long size) {
    static std::map<long, Orbits> cache;
    auto hit = cache.find(size);
    if (hit != cache.end()) return hit->second;
    if (!(0 <= size && size <= 6)) throw py::ValueError("supported internal size is zero through six");
    std::vector<Edge> pairs;
    for (int a = 0; a < size; a++)
        for (int b = a + 1; b < size; b++) pairs.push_back({a, b});
    std::map<Edge, unsigned> bits;
    for (size_t i = 0; i < pairs.size(); i++) bits[pairs[i]] = 1u << i;
    std::vector<std::vector<unsigned>> maps;
    std::vector<int> order((size_t)size);
    for (int i = 0; i < size; i++) order[(size_t)i] = i;
    do {
        std::vector<unsigned> m;
        for (const Edge& p : pairs) {
            int x = order[(size_t)p.first], y = order[(size_t)p.second];
            if (x > y) std::swap(x, y);
            m.push_back(bits.at({x, y}));
        }
        maps.push_back(m);
    } while (std::next_permutation(order.begin(), order.end()));
    std::vector<unsigned char> checked((size_t)1 << pairs.size(), 0);
    Orbits out;
    for (size_t mask = 0; mask < checked.size(); mask++) {
        if (checked[mask]) continue;
        std::vector<size_t> indices;
        for (size_t i = 0; i < pairs.size(); i++)
            if ((mask >> i) & 1) indices.push_back(i);
        std::vector<Edge> edges;
        for (size_t i : indices) edges.push_back(pairs[i]);
        std::vector<unsigned long> neighbors = adjacency((int)size, edges);
        bool bad = false;
        for (unsigned long n : neighbors) bad = bad || popcount(n) > 3;
        if (bad) {
            checked[mask] = 2;
            out.invalid++;
            continue;
        }
        std::set<unsigned> images;
        for (const auto& mapping : maps) {
            unsigned s = 0;
            for (size_t i : indices) s += mapping[i];
            images.insert(s);
        }
        bool overlap = false;
        for (unsigned image : images) overlap = overlap || checked[image];
        if (overlap || *images.begin() != mask) throw py::ValueError("overlapping or noncanonical internal orbit");
        for (unsigned image : images) checked[image] = 1;
        out.legal += (long)images.size();
        out.representatives.push_back({(unsigned)mask, edges, neighbors});
    }
    bool all = true;
    for (unsigned char c : checked) all = all && c;
    if (out.legal + out.invalid != (long)checked.size() || !all) throw py::ValueError("incomplete exact mask partition");
    return cache[size] = out;
}

// returns false for Python None
bool independent_costs(const std::vector<unsigned long>& neighbors, const std::vector<long>& stubs, long slack, Costs& out) {
    const size_t size = neighbors.size();
    std::vector<std::optional<long>> costs((size_t)slack + 1);
    std::vector<unsigned char> valid((size_t)1 << size, 0);
    std::vector<long> sums(valid.size(), 0), counts(valid.size(), 0);
    valid[0] = 1;
    costs[0] = 0;
    for (size_t mask = 1; mask < valid.size(); mask++) {
        const size_t bit = mask & (~mask + 1);
        const size_t rest = mask - bit;
        const size_t vertex = (size_t)__builtin_ctzl(bit);
        if (!valid[rest] || (rest & neighbors[vertex])) continue;
        const long count = counts[rest] + 1;
        if (count > slack) return false;
        const long amount = sums[rest] + stubs[vertex];
        valid[mask] = 1;
        counts[mask] = count;
        sums[mask] = amount;
        if (!costs[(size_t)count] || amount < *costs[(size_t)count]) costs[(size_t)count] = amount;
    }
    out.clear();
    for (const auto& c : costs)
        if (c) out.push_back(*c);
    return true;
}

void combinations(const std::vector<int>& items, size_t width, size_t start, std::vector<int>& current, std::vector<std::vector<int>>& out) {
    if (current.size() == width) {
        out.push_back(current);
        return;
    }
    for (size_t i = start; i < items.size(); i++) {
        current.push_back(items[i]);
        combinations(items, width, i + 1, current, out);
        current.pop_back();
    }
}


OrbitInfo orbit_counts(long size) {
    const Orbits& o = orbits(size);
    return {(long)o.representatives.size(), o.legal, o.invalid};
}

std::optional<CubicSignatures> cubic_signatures(long zeros, long ones, long twos, long threes, long alpha) {
    static std::map<std::array<long, 5>, std::optional<CubicSignatures>> cache;
    const std::array<long, 5> ckey = {zeros, ones, twos, threes, alpha};
    auto hit = cache.find(ckey);
    if (hit != cache.end()) return hit->second;
    std::optional<CubicSignatures> result;
    if (zeros < 0 || ones < 0 || twos < 0 || threes < 0 || alpha < 0) throw py::ValueError("noninteger or negative histogram");
    if (threes > 6 || ones + twos > 2) return cache[ckey] = std::nullopt;
    if (zeros > alpha) return cache[ckey] = CubicSignatures{};
    std::vector<long> labels;
    for (long i = 0; i < ones; i++) labels.push_back(1);
    for (long i = 0; i < twos; i++) labels.push_back(2);
    const long size = threes + (long)labels.size();
    std::vector<long> caps((size_t)threes, 3);
    caps.insert(caps.end(), labels.begin(), labels.end());
    std::set<Signature> found;
    long covered = 0;
    for (const Orbit& orbit : orbits(threes).representatives) {
        std::vector<int> unsaturated;
        for (size_t v = 0; v < orbit.neighbors.size(); v++)
            if (popcount(orbit.neighbors[v]) < 3) unsaturated.push_back((int)v);
        for (long mutual = 0; mutual < 1 + (labels.size() == 2 ? 1 : 0); mutual++) {
            std::vector<std::vector<std::vector<int>>> links;
            for (long cap : labels) {
                std::vector<std::vector<int>> groups;
                for (long width = 0; width <= cap - mutual; width++) {
                    std::vector<int> current;
                    combinations(unsaturated, (size_t)width, 0, current, groups);
                }
                links.push_back(groups);
            }
            // product(*links)
            std::vector<size_t> index(links.size(), 0);
            bool empty_product = false;
            for (const auto& l : links) empty_product = empty_product || l.empty();
            if (empty_product) continue;
            while (true) {
                std::vector<Edge> edges = orbit.edges;
                if (mutual) edges.push_back({(int)threes, (int)threes + 1});
                for (size_t i = 0; i < links.size(); i++)
                    for (int vertex : links[i][index[i]]) edges.push_back({vertex, (int)threes + (int)i});
                std::vector<unsigned long> graph = adjacency((int)size, edges);
                std::vector<long> stubs;
                bool negative = false;
                for (size_t v = 0; v < graph.size(); v++) {
                    long s = caps[v] - popcount(graph[v]);
                    stubs.push_back(s);
                    negative = negative || s < 0;
                }
                if (!negative) {
                    covered++;
                    Costs costs;
                    if (independent_costs(graph, stubs, alpha - zeros, costs)) {
                        long triangles = 0;
                        for (const Edge& e : edges) triangles += popcount(graph[(size_t)e.first] & graph[(size_t)e.second]);
                        triangles /= 3;
                        Costs full((size_t)zeros, 0);
                        full.insert(full.end(), costs.begin(), costs.end());
                        found.insert({(long)edges.size(), triangles, full});
                    }
                }
                size_t pos = links.size();
                while (pos > 0) {
                    pos--;
                    if (++index[pos] < links[pos].size()) break;
                    index[pos] = 0;
                    if (pos == 0) {
                        pos = links.size() + 1;
                        break;
                    }
                }
                if (pos == links.size() + 1 || links.empty()) break;
            }
        }
    }
    CubicSignatures out;
    out.items.assign(found.begin(), found.end());
    out.covered = covered;
    return cache[ckey] = out;
}

bool feasible_signature(const sign::TriangleTable& table, const std::map<long, long>& floors, long population, long alpha, long edges, long triangles, long wedges,
                        long maximum, const std::array<long, 4>& histogram, const Signature& signature) {
    const long internal = std::get<0>(signature), low_triangles = std::get<1>(signature);
    const Costs& costs = std::get<2>(signature);
    const long ones = histogram[1], twos = histogram[2], threes = histogram[3];
    const long core = population - (histogram[0] + histogram[1] + histogram[2] + histogram[3]);
    const long degree_sum = ones + 2 * twos + 3 * threes;
    const long core_edges = edges - degree_sum + internal, allowance = triangles - low_triangles;
    auto fl = floors.find(core);
    if (fl == floors.end()) throw py::KeyError(std::to_string(core));
    if (!(fl->second <= core_edges && core_edges <= core * (core - 1) / 2) || allowance < 0) return false;
    for (size_t count = 0; count < costs.size(); count++) {
        const long left = std::max(0L, core - costs[count]), independent = alpha - (long)count;
        if (left) {
            std::optional<long> needed = independent ? table.needed_edges(left, independent, allowance) : std::nullopt;
            if (!needed || *needed > core_edges) return false;
        }
    }
    if (core >= 3) {
        const long crosses = degree_sum - 2 * internal;
        const long core_wedges = std::max(0L, wedges - twos - 3 * threes - crosses * (maximum - 1));
        if (2 * core_wedges > (core - 2) * core_edges + 3 * allowance) return false;
    }
    return true;
}

// profiles(...): calls `emit` for every sorted profile in the order of the Python generator; `emit` returns true to stop the walk
bool profiles(long maximum, long degree_total, long wedges, const std::vector<long>& prefix, const Options& costs, const std::vector<long>& budgets,
              const std::function<void()>& visit, const std::function<bool(const std::vector<long>&)>& emit) {
    const long size = (long)prefix.size() - 1;
    const long scale = lcm_range(maximum + 1);
    std::vector<long> inverse;
    for (long degree = 0; degree <= maximum; degree++) inverse.push_back(scale / (degree + 1));
    std::function<bool(long, long, long, long, long, const std::vector<long>&, std::vector<long>&)> walk = [&](long top, long left, long total, long square, long reciprocal,
                                                                                                              const std::vector<long>& budget,
                                                                                                              std::vector<long>& high) -> bool {
        visit();
        long least = budget[0];
        for (long b : budget) least = std::min(least, b);
        if (reciprocal < 0 || least < 0 || !(0 <= total && total <= top * left) || !(0 <= square && square <= top * total)) return false;
        if (!left) {
            if (total == 0 && square == 0) return emit(high);
            return false;
        }
        const long small = total / left, extra = total % left;
        const long lower_square = left * small * small + extra * (2 * small + 1);
        const long lower_inverse = (left - extra) * inverse[(size_t)small] + (extra ? extra * inverse[(size_t)small + 1] : 0);
        if (square < lower_square || reciprocal < lower_inverse) return false;
        if (top) {
            const long full = total / top, part = total % top;
            if (square > full * top * top + part * part) return false;
        }
        const long seen = degree_total - total;
        if (top <= 3) {
            if (((square - total) % 2 + 2) % 2) return false;
            const long limit = 1 + (top == 3 ? std::min(left, total / 3) : 0);
            for (long threes = 0; threes < limit; threes++) {
                const long twos = (square - total) / 2 - 3 * threes;
                const long ones = total - 3 * threes - 2 * twos;
                const long zeros = left - threes - twos - ones;
                const long counts[4] = {zeros, ones, twos, threes};
                bool bad = false;
                for (long c : counts) bad = bad || c < 0;
                for (long degree = top + 1; degree < 4; degree++) bad = bad || counts[degree] != 0;
                if (bad) continue;
                for (long degree = 0; degree < 4; degree++)
                    if (counts[degree] && !costs.count(degree)) bad = true;
                if (bad) continue;
                long inv_sum = 0;
                for (long degree = 0; degree < 4; degree++)
                    if (counts[degree]) inv_sum += counts[degree] * inverse[(size_t)degree];
                if (inv_sum > reciprocal) continue;
                for (size_t column = 0; column < budget.size() && !bad; column++) {
                    long s = 0;
                    for (long degree = 0; degree < 4; degree++)
                        if (counts[degree]) s += counts[degree] * costs.at(degree)[column];
                    if (s > budget[column]) bad = true;
                }
                if (bad) continue;
                std::vector<long> low;
                for (long degree = 3; degree >= 0; degree--)
                    for (long i = 0; i < counts[degree]; i++) low.push_back(degree);
                long running = seen;
                for (size_t i = 0; i < low.size(); i++) {
                    running += low[i];
                    if (running > prefix[high.size() + 1 + i]) bad = true;
                }
                if (bad) continue;
                std::vector<long> full = high;
                full.insert(full.end(), low.begin(), low.end());
                if (emit(full)) return true;
            }
            return false;
        }
        long max_count = costs.count(top) ? std::min({left, total / top, square / (top * top)}) : 0;
        for (long count = 1; count <= max_count; count++)
            if (seen + top * count > prefix[high.size() + (size_t)count]) {
                max_count = count - 1;
                break;
            }
        for (long count = max_count; count >= 0; count--) {
            std::vector<long> after = budget;
            if (count)
                for (size_t i = 0; i < budget.size(); i++) after[i] = budget[i] - count * costs.at(top)[i];
            const size_t before = high.size();
            for (long i = 0; i < count; i++) high.push_back(top);
            bool stop = walk(top - 1, left - count, total - top * count, square - top * top * count, reciprocal - count * inverse[(size_t)top], after, high);
            high.resize(before);
            if (stop) return true;
        }
        return false;
    };
    std::vector<long> high;
    return walk(maximum, size, degree_total, 2 * wedges + degree_total, INDEPENDENCE * scale, budgets, high);
}

// ---------------------------------------------------------------- test_incumbent.Census
Census::Census() {
    base = checked("sign-5746/coord-joint-review");
    frozen = checked("profile-5794/review-1");
    require_v(js::equal(frozen.at("status"), base.at("status")) && eq_str(base.at("status"), "PASS") && js::equal(checked("profile-5794/coord-replay"), frozen),
              "missing confirmed 5794");
    const js::Value& source = base.at("a23");
    const js::Value& data = source.at("rank_bound");
    Q cut = fr_of(data.at("negative_projection_cut"));
    EdgeBound bound = edge_bound(NEAR, 4, fr_of(data.at("cosine_upper")), &cut, true);
    DegreeProfile prof = degree_profile(bound, true);
    floors = prof.floors;
    degree_caps = prof.by_edges;
    js::Value fj = js::Value::object();
    for (const auto& kv : floors) fj.set(std::to_string(kv.first), js::Value::integer(kv.second));
    require_v(js::equal(bound.json, data) && js::equal(fj, source.at("induced_floors_by_size")), "inherited rank input changed");
    floor = bound.edge_floor;
    floors[NEAR] = floor;
    Q w0 = fr_of(source.at("degree_tally").at("edge_weight")), w1 = fr_of(source.at("degree_tally").at("triple_weight"));
    scale = qlcm_den(w0, w1);
    edge_cost = qnum(w0) * (scale / qden(w0));
    triple_cost = qnum(w1) * (scale / qden(w1));
    incumbent = fr_of(frozen.at("tally").at("credit")) * scale;
    require_v(incumbent.is_integer() && floor == 69 && w0 > Q(0) && w1 > Q(0), "invalid exact price");
}

void Census::visit() {
    visits++;
    require_v(visits <= NODE_LIMIT, "joint cubic-profile node budget exhausted");
}

std::pair<Q, long> Census::price(long edges, long wedges, long triangles) const {
    const long ones = std::max(806L, (NEAR - 2) * edges - wedges + triangles);
    return {Q(edges - 42) * edge_cost + Q(ones - 806) * triple_cost, ones};
}

std::vector<Census::RowItem> Census::rows(const Q& limit) {
    std::vector<RowItem> out;
    for (long edges = floor; edges <= comb(NEAR, 2); edges++) {
        if (Q(edges - 42) * edge_cost > limit) break;
        const long maximum = degree_caps.at(edges).first, wedge_cap = degree_caps.at(edges).second;
        for (long wedges = sign::balanced(2 * edges, NEAR, 2); wedges <= wedge_cap; wedges++) {
            std::optional<long> triangle_min = table.triangle_floor(edges, wedges, 0, maximum);
            if (!triangle_min) continue;
            auto sc = price(edges, wedges, *triangle_min);
            if (sc.first <= limit && sc.second <= comb(NEAR, 3)) out.push_back({sc.first, edges, wedges, *triangle_min});
        }
    }
    return out;
}

const Options& Census::options(long edges, long triangles) {
    const std::array<long, 2> k = {edges, triangles};
    auto it = options_cache_.find(k);
    if (it != options_cache_.end()) return it->second;
    Options o;
    for (const auto& t : table.options(NEAR, INDEPENDENCE, edges, triangles)) o[t[0]] = {t[1], t[2], sign::balanced(t[0], INDEPENDENCE, 2)};
    return options_cache_[k] = o;
}

bool Census::old_low(long edges, long wedges, long triangles, long zeros, long ones, long twos) {
    const std::array<long, 6> k = {edges, wedges, triangles, zeros, ones, twos};
    auto it = old_cache_.find(k);
    if (it != old_cache_.end()) return it->second;
    const std::pair<long, long> profile = {degree_caps.at(edges).first, wedges};
    bool r = !leaf_choices(table, NEAR, INDEPENDENCE, edges, triangles, zeros, ones, &profile).empty() &&
             feasible(table, floors, NEAR, INDEPENDENCE, edges, triangles, zeros, ones, twos);
    return old_cache_[k] = r;
}

NewLow Census::new_low(long edges, long wedges, long triangles, const std::array<long, 4>& histogram) {
    const std::array<long, 7> k = {edges, wedges, triangles, histogram[0], histogram[1], histogram[2], histogram[3]};
    auto it = new_cache_.find(k);
    if (it == new_cache_.end()) {
        NewLow r{false, std::nullopt};
        auto data = cubic_signatures(histogram[0], histogram[1], histogram[2], histogram[3], INDEPENDENCE);
        if (!data) r = {true, std::nullopt};
        else
            for (const Signature& s : data->items)
                if (feasible_signature(table, floors, NEAR, INDEPENDENCE, edges, triangles, wedges, degree_caps.at(edges).first, histogram, s)) {
                    r = {true, s};
                    break;
                }
        it = new_cache_.emplace(k, r).first;
    }
    return it->second;
}

long Census::allowed_triangle_max(long edges, long wedges, const Q& limit) const {
    Q floored = qfloor_q((limit - Q(edges - 42) * edge_cost) / triple_cost);
    long permitted_ones = std::min(comb(NEAR, 3), 806 + (long)floored.to_double());
    return std::min(wedges / 3, permitted_ones - (NEAR - 2) * edges + wedges);
}

Witness Census::make_witness(long edges, long wedges, long triangles, const std::vector<long>& degrees, const std::array<long, 4>& histogram,
                             const std::optional<Signature>& signature) const {
    Witness w;
    w.edges = edges;
    w.wedges = wedges;
    w.triangles = triangles;
    w.ones = price(edges, wedges, triangles).second;
    w.degrees = degrees;
    w.histogram = histogram;
    w.signature = signature;
    return w;
}

std::optional<Witness> Census::witness(long edges, long wedges, long triangles) {
    cases++;
    std::vector<long> prefix = {0};
    for (long count = 1; count <= NEAR; count++) prefix.push_back(edges - floors.at(NEAR - count) + comb(count, 2));
    const long maximum = degree_caps.at(edges).first;
    const std::vector<long> budgets = {(NEAR - 3) * triangles, (NEAR - 2) * edges - 2 * wedges + 3 * triangles, 3 * triangles};
    std::optional<Witness> found;
    profiles(maximum, 2 * edges, wedges, prefix, options(edges, triangles), budgets, [this] { visit(); }, [&](const std::vector<long>& degrees) {
        const std::array<long, 4> histogram = low_histogram(degrees);
        if (!old_low(edges, wedges, triangles, histogram[0], histogram[1], histogram[2])) return false;
        old_profiles++;
        NewLow nl = new_low(edges, wedges, triangles, histogram);
        if (!nl.first) return false;
        long sum = 0, wedge_sum = 0;
        Q reciprocal(0);
        for (long d : degrees) {
            sum += d;
            wedge_sum += comb(d, 2);
            reciprocal += Q(1, d + 1);
        }
        require_v(sum == 2 * edges && wedge_sum == wedges && reciprocal <= Q(INDEPENDENCE), "unverified integer profile");
        oversized += nl.second ? 0 : 1;
        found = make_witness(edges, wedges, triangles, degrees, histogram, nl.second);
        return true;
    });
    return found;
}

js::Value witness_json(const Witness& w) {
    js::Value r = js::Value::object();
    r.set("row", jl({w.edges, w.wedges, w.triangles, w.ones}));
    r.set("degrees", jl(w.degrees));
    r.set("low_histogram", jl({w.histogram[0], w.histogram[1], w.histogram[2], w.histogram[3]}));
    if (w.signature) {
        js::Value s = js::Value::array();
        s.push(js::Value::integer(std::get<0>(*w.signature)));
        s.push(js::Value::integer(std::get<1>(*w.signature)));
        s.push(jl(std::get<2>(*w.signature)));
        r.set("cubic_signature", s);
    } else {
        r.set("cubic_signature", js::Value::null());
    }
    r.set("oversized_family_retained", js::Value::boolean(!w.signature));
    return r;
}

// ---------------------------------------------------------------- price_cubic.reprice
js::Value reprice(Census& census, const Q& reserve) {
    Q limit = qceil_q(census.incumbent + (reserve + Q(1) / Q::parse("1000000000000000000000000")) * census.scale);
    std::vector<Census::RowItem> rows = census.rows(limit - Q(1));
    std::sort(rows.begin(), rows.end(), [](const Census::RowItem& a, const Census::RowItem& b) {
        if (a.score != b.score) return a.score < b.score;
        return std::make_tuple(a.edges, a.wedges, a.triangles) < std::make_tuple(b.edges, b.wedges, b.triangles);
    });
    Q best = limit;
    std::optional<Witness> selected;
    long rows_tested = 0;
    for (const auto& item : rows) {
        if (item.score >= best) break;
        rows_tested++;
        const long edges = item.edges, wedges = item.wedges, lower = item.triangles;
        long triangles = lower;
        std::optional<Witness> witness = census.witness(edges, wedges, lower);
        if (!witness) {
            long upper = census.allowed_triangle_max(edges, wedges, best - Q(1));
            if (upper <= lower) continue;
            witness = census.witness(edges, wedges, upper);
            if (!witness) continue;
            long left = lower;
            while (left + 1 < upper) {
                long middle = (left + upper) / 2;
                auto candidate = census.witness(edges, wedges, middle);
                if (!candidate) left = middle;
                else {
                    upper = middle;
                    witness = candidate;
                }
            }
            triangles = upper;
        }
        best = census.price(edges, wedges, triangles).first;
        selected = witness;
    }
    require_v(best > census.incumbent && rows_tested > 0, "no strict cubic price gain");
    js::Value r = js::Value::object();
    r.set("credit", jq(best / census.scale));
    r.set("old_credit", jq(census.incumbent / census.scale));
    r.set("price_ceiling", jq(limit / census.scale));
    r.set("slots_below_ceiling", jint((long long)rows.size()));
    r.set("rows_tested", jint(rows_tested));
    r.set("degree_probes", jint(census.cases));
    r.set("previous_gate_profiles_seen", jint(census.old_profiles));
    r.set("oversized_witnesses_retained", jint(census.oversized));
    r.set("search_nodes", jint(census.visits));
    r.set("minimizing_relaxed_profile", selected ? witness_json(*selected) : js::Value::null());
    return r;
}
js::Value cubic_run(const std::string& output, bool replay, std::string* line) {
    const std::string res = pjoin(paths().schur, "residual-5555");
    Census census;
    const js::Value& frozen = census.frozen.at("global");
    js::Value probe = checked("cubic-5824/probe-1");
    require_v(eq_str(probe.at("status"), "INCUMBENT PRICE EXCLUDED") && fr_of(probe.at("exact_credit")) * census.scale == census.incumbent,
              "missing exact finite incumbent probe");
    js::Value selected;
    if (replay) {
        selected = checked("cubic-5824/stage-1");
        require_v(eq_str(selected.at("status"), "LOCAL PASS"), "missing staged cubic price");
        const std::string restored = util::join(output, "original-5794");
        util::mkdir_new(restored);
        profiles_run(restored, "paths-1", true, true, true, true, nullptr);
        require_v(util::read_file(util::join(restored, "result.json")) == util::read_file(pjoin(res, "profile-5794/coord-replay/result.json")),
                  "original 5794 replay did not reproduce");
    }
    Q old_cap = fr_of(frozen.at("assembly").at("L"));
    Q a22 = fr_of(frozen.at("M26")) > fr_of(frozen.at("M27_a22")) ? fr_of(frozen.at("M26")) : fr_of(frozen.at("M27_a22"));
    require_v(old_cap == fr_of(frozen.at("M27_a23")) && fr_of(frozen.at("M27_a23")) > a22, "no available a23 headroom");
    js::Value tally = reprice(census, old_cap - a22);
    Joint joint;
    Q old22 = fr_of(frozen.at("credit22")), old23 = fr_of(frozen.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(old22, old23)), frozen), "old full assembly does not reproduce");
    Evaluation nw = joint.evaluate(old22, old23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    require_v(nw.M26 == fr_of(frozen.at("M26")) && nw.M27_a22 == fr_of(frozen.at("M27_a22")) && nw.credit22 == fr_of(frozen.at("credit22")) && nw.assembly.L >= a22,
              "a frozen a22 competitor changed");
    py::Arb before = density(old_cap), after = density(nw.assembly.L);
    require_v(before - after > d4::os::arb_from_fr(Q(1, 1000000000000000L)), "unrounded 1e-15 gain gate did not pass");
    js::Value report = js::Value::object();
    report.set("source", jint(5831));
    report.set("tally", tally);
    report.set("global", evaluation_json(nw));
    report.set("old_density_interval", dbracket_json(decimal_bracket(before, 30)));
    report.set("new_density_interval", dbracket_json(decimal_bracket(after, 30)));
    report.set("gain_interval", dbracket_json(decimal_bracket(before - after, 30)));
    report.set("remaining_a23_only_density_headroom", dbracket_json(decimal_bracket(after - density(a22), 30)));
    if (replay) {
        bool ok = true;
        size_t others = 0;
        for (size_t i = 0; i < selected.keys.size(); i++) {
            if (selected.keys[i] == "status") continue;
            others++;
            const js::Value* mine = report.get(selected.keys[i]);
            ok = ok && mine && js::equal(*mine, selected.vals[i]);
        }
        require_v(ok && others == report.keys.size(), "cubic replay changed");
    }
    js::Value out = report;
    out.set("status", js::Value::str(replay ? "PASS" : "LOCAL PASS"));
    save_result(output, "result.json", out);
    if (line) *line = std::string("D4 CUBIC ") + (replay ? "REPLAY" : "SELECTION") + ": PASS < " + nw.strict_15dp;
    return report;
}

}  // namespace d4s::price
