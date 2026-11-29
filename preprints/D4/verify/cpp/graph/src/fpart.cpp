#include "fpart.hpp"

#include <algorithm>
#include <map>
#include <set>

#include "jx.hpp"
#include "paths.hpp"

namespace d4g {

const std::map<std::pair<int, int>, i64> SEEDS10 = {{{9, 2}, 13}, {{10, 3}, 4}, {{12, 3}, 10}, {{13, 3}, 16},
                                                    {{14, 4}, 4}, {{15, 4}, 7}, {{16, 4}, 6}};

Propagated propagate() {
    const Paths& P = paths();
    HullTable base = make_table("v10");
    Induction control(22, 5, SEEDS10);
    py::require(control.lower == base.lower, "independent induction equals the tenth table");
    py::require(control.min_edge.size() == base.edge.size(), "edge tables");
    for (const auto& [key, values] : control.min_edge) {
        std::vector<i64> capped;
        for (i64 bound : values) capped.push_back(std::min<i64>(bound, comb(key.first, 2) + 1));
        auto it = base.edge.find(key);
        py::require(it != base.edge.end() && it->second == capped, "min-edge rows equal the producer's");
    }
    js::Value receipt = read_json(util::join(P.G4, "q11.json"));
    py::require(receipt.at("status").as_str() == "EXACT_RECONSTRUCTED_Q11_ALPHA3_SEVEN_PASS" && receipt.at("q11_alpha3").as_i64() == 7, "q11 receipt");
    std::map<std::pair<int, int>, i64> seeds = SEEDS10;
    seeds[{11, 3}] = 7;
    Induction table(22, 5, seeds);
    py::require(table.lower.size() == base.lower.size(), "same keys");
    for (const auto& [k, old] : base.lower) {
        auto it = table.lower.find(k);
        py::require(it != table.lower.end() && it->second >= old, "eleventh table dominates the tenth");
    }
    return Propagated{std::move(base), std::move(table)};
}

js::Value empty_free_part(const std::vector<i64>& degrees, const Floors& order_floors) {
    js::Value out = jv::obj();
    if (std::find(degrees.begin(), degrees.end(), 4) != degrees.end()) {
        i64 cap = 12 - order_floors.at({17, 4});
        py::require(cap == 1);
        out.set("empty_U_excluded", jv::b(true));
        out.set("four_triangle_hits_required", jv::i(3));
        out.set("four_hit_cap", jv::i(cap));
        return out;
    }
    py::require(*std::min_element(degrees.begin(), degrees.end()) == 5);
    py::require(12 - order_floors.at({16, 4}) == 3);
    i64 fives = count_of(degrees, 5);
    i64 min_two_triangle_fives = 3 * fives + (22 - fives) - 36;
    i64 incidences = 5 * min_two_triangle_fives;
    i64 capacity = 0;
    for (i64 degree : degrees)
        if (degree != 5) capacity += floordiv(12 - order_floors.at({(int)(21 - degree), 4}), 2);
    py::require(min_two_triangle_fives > 0 && incidences > capacity);
    out.set("empty_U_excluded", jv::b(true));
    out.set("required_five_to_high_incidences", jv::i(incidences));
    out.set("available_high_incidences", jv::i(capacity));
    out.set("minimum_two_triangle_fives", jv::i(min_two_triangle_fives));
    return out;
}

js::Value saturated_eight(i64 edges, const std::vector<i64>& degrees, const std::vector<i64>& ambient, const std::vector<i64>& external,
                          const std::vector<unsigned>& adjacency, const std::map<i64, i64>& caps) {
    if (edges != 62 || count_of(degrees, 8) != 1 || count_of(degrees, 7) != 7) return jv::null();
    py::require(ambient.size() == external.size(), "zip(strict=True)");
    for (size_t i = 0; i < ambient.size(); ++i)
        if (external[i] != caps.at(ambient[i])) return jv::null();
    for (size_t l = 0; l < ambient.size(); ++l)
        for (size_t r = l + 1; r < ambient.size(); ++r)
            if (ambient[l] == 5 && ambient[r] == 5 && (adjacency.at(l) >> r & 1)) {
                js::Value out = jv::obj();
                out.set("reason", jv::s("saturated free fives must share the eight's unique non-seven neighbor"));
                out.set("adjacent_free_fives", jv::ints({(i64)l, (i64)r}));
                return out;
            }
    return jv::null();
}

static const std::set<std::tuple<i64, i64, i64>> FREEPART_CONTEXTS = {{61, 280, 12}, {61, 281, 12}, {62, 306, 12}, {62, 307, 12}};

js::Value cover_rows(const std::vector<js::Value>& profiles, const Lower& lower, const Catalog& cat) {
    Floors order_floors = floors_by_order(lower);
    std::map<i64, i64> caps;
    for (i64 degree : {4, 5}) caps[degree] = 12 - order_floors.at({(int)(21 - degree), 4});
    py::require(caps == std::map<i64, i64>({{4, 1}, {5, 3}}) && 5 * std::max(caps.at(4), caps.at(5)) < 36);
    py::require(order_floors.at({14, 4}) > 0);

    std::map<std::tuple<i64, i64, i64, i64, i64>, bool> union_cache;
    auto union_ok = [&](i64 bearing, i64 alpha, i64 positive, i64 low, i64 high) {
        auto key = std::make_tuple(bearing, alpha, positive, low, high);
        auto it = union_cache.find(key);
        if (it != union_cache.end()) return it->second;
        i64 overlap = std::min<i64>(3, positive);
        bool result = false;
        for (i64 size = low; size <= high; ++size) {
            py::require(overlap != 0 || size == 0);
            i64 hit = overlap ? floordiv(size + overlap - 1, overlap) : 0;
            if ((alpha != 4 || bearing - size <= 4) && hit + order_floors.at({(int)(bearing - size), (int)(5 - alpha)}) <= 12) {
                result = true;
                break;
            }
        }
        union_cache[key] = result;
        return result;
    };
    struct GraphData {
        std::vector<i64> internal;
        std::vector<std::vector<i64>> masks;
    };
    std::map<std::pair<int, int>, GraphData> data_cache;
    auto data = [&](int order, int graph) -> const GraphData& {
        auto key = std::make_pair(order, graph);
        auto it = data_cache.find(key);
        if (it != data_cache.end()) return it->second;
        const auto& adjacency = cat.levels.at(order).graphs.at(graph);
        GraphData g;
        for (unsigned m : adjacency) g.internal.push_back(bit_count(m));
        for (unsigned selected = 1; selected < (1u << order); ++selected) {
            bool ok = true;
            for (int v = 0; v < order && ok; ++v)
                if (selected >> v & 1) ok = !(adjacency[v] & selected);
            if (!ok) continue;
            std::vector<i64> verts;
            for (int v = 0; v < order; ++v)
                if (selected >> v & 1) verts.push_back(v);
            g.masks.push_back(verts);
        }
        return data_cache.emplace(key, std::move(g)).first->second;
    };

    js::Value results = jv::arr();
    for (const js::Value& row : profiles) {
        i64 edges = row.at("E").as_i64(), wedges = row.at("W").as_i64(), triangles = row.at("T").as_i64();
        std::vector<i64> degrees;
        for (const js::Value& x : row.at("degrees").arr) degrees.push_back(x.as_i64());
        py::require(FREEPART_CONTEXTS.count({edges, wedges, triangles}) && degrees.size() == 22);
        i64 wsum = 0;
        for (i64 d : degrees) wsum += d * (d - 1) / 2;
        py::require(sum(degrees) == 2 * edges && wsum == wedges);
        // incidence_caps: {degree: min(12 - table.lower[21,5,edges-degree], 12 - order_floors[21-degree,4]) for degree in set(degrees)}
        js::Value incidence = jv::obj();
        std::map<i64, i64> incidence_caps;
        for (i64 degree : pyset_order(degrees)) {
            i64 lo = lower.at({21, 5, (int)(edges - degree)});
            i64 v = std::min(12 - lo, 12 - order_floors.at({(int)(21 - degree), 4}));
            incidence_caps[degree] = v;
            incidence.set(std::to_string(degree), jv::i(v));
        }
        for (const auto& kv : incidence_caps) py::require(kv.second < 6);
        i64 max_fours = count_of(degrees, 4), max_fives = count_of(degrees, 5);
        OrderedCounter counts;
        counts["assignments"] = 0;
        counts["degree_rejections"] = 0;
        counts["union_rejections"] = 0;
        counts["saturated_eight_rejections"] = 0;
        counts["survivors"] = 0;
        js::Value survivors = jv::arr(), anchor_rejections = jv::arr();
        for (i64 order = 1; order <= std::min<i64>(13, max_fours + max_fives); ++order) {
            i64 bearing = 22 - order;
            const auto& graphs = cat.levels.at(order).graphs;
            for (i64 graph = 0; graph < (i64)graphs.size(); ++graph) {
                const GraphData& gd = data((int)order, (int)graph);
                for (i64 fives = std::max<i64>(0, order - max_fours); fives <= std::min(order, max_fives); ++fives) {
                    std::vector<int> idx(fives);
                    for (int i = 0; i < fives; ++i) idx[i] = i;
                    bool more = true;
                    while (more) {
                        std::vector<i64> ambient(order, 4);
                        for (int v : idx) ambient[v] = 5;
                        std::vector<i64> external;
                        for (i64 i = 0; i < order; ++i) external.push_back(ambient[i] - gd.internal[i]);
                        ++counts["assignments"];
                        bool bad = false;
                        for (i64 i = 0; i < order; ++i)
                            if (!(0 <= external[i] && external[i] <= caps.at(ambient[i]))) bad = true;
                        if (bad) {
                            ++counts["degree_rejections"];
                        } else {
                            bool union_rejected = false;
                            for (const auto& selected : gd.masks) {
                                std::vector<i64> outside;
                                i64 positive = 0;
                                for (i64 v : selected) {
                                    outside.push_back(external[v]);
                                    positive += external[v] > 0 ? 1 : 0;
                                }
                                i64 omax = *std::max_element(outside.begin(), outside.end());
                                if (!union_ok(bearing, (i64)selected.size(), positive, omax, std::min(bearing, sum(outside)))) {
                                    ++counts["union_rejections"];
                                    union_rejected = true;
                                    break;
                                }
                            }
                            if (!union_rejected) {
                                js::Value record = jv::obj();
                                record.set("order", jv::i(order));
                                record.set("catalog_index", jv::i(graph));
                                record.set("ambient", jv::ints(ambient));
                                record.set("external_degrees", jv::ints(external));
                                js::Value exclusion = saturated_eight(edges, degrees, ambient, external, graphs[graph], caps);
                                if (!exclusion.is_null()) {
                                    ++counts["saturated_eight_rejections"];
                                    record.set("exclusion", exclusion);
                                    anchor_rejections.push(record);
                                } else {
                                    ++counts["survivors"];
                                    survivors.push(record);
                                }
                            }
                        }
                        int i = (int)fives - 1;
                        while (i >= 0 && idx[i] == (int)order - (int)fives + i) --i;
                        if (i < 0) {
                            more = false;
                        } else {
                            ++idx[i];
                            for (int j = i + 1; j < fives; ++j) idx[j] = idx[j - 1] + 1;
                        }
                    }
                }
            }
        }
        py::require(counts.get("assignments") == counts.get("degree_rejections") + counts.get("union_rejections") +
                                                     (i64)survivors.size() + (i64)anchor_rejections.size());
        js::Value out = jv::obj();
        out.set("E", jv::i(edges));
        out.set("W", jv::i(wedges));
        out.set("T", jv::i(triangles));
        out.set("degrees", jv::ints(degrees));
        out.set("bearing_triangle_incidence_caps", incidence);
        out.set("empty_U", empty_free_part(degrees, order_floors));
        js::Value cc = jv::obj();
        for (const auto& [k, v] : counts.items) cc.set(k, jv::i(v));
        out.set("cover_counts", cc);
        out.set("anchor_rejections", anchor_rejections);
        out.set("surviving_free_parts", survivors);
        results.push(out);
    }
    return results;
}

bool k2_covers(const js::Value& c) {
    if (!js::equal(c.at("u"), jv::i(2))) return false;
    if (!js::equal(c.at("ambient"), jv::ints({5, 5})) || !js::equal(c.at("ext"), jv::ints({4, 4}))) return false;
    const js::Value& edges = c.at("u_edges");
    if (edges.arr.empty()) return false;
    for (const js::Value& e : edges.arr)
        if (!js::equal(e, jv::ints({0, 1}))) return false;
    return true;
}

bool k2_covers(const FreeCase& c) {
    if (c.u != 2 || c.ambient != std::vector<i64>({5, 5}) || c.ext != std::vector<i64>({4, 4})) return false;
    if (c.u_edges.empty()) return false;
    for (const auto& e : c.u_edges)
        if (e != std::make_pair<i64, i64>(0, 1)) return false;
    return true;
}

js::Value check_profile(const std::vector<i64>& degrees, i64 edge_floor20, const Floors& floors) {
    py::require(degrees.size() == 22 && *std::min_element(degrees.begin(), degrees.end()) == 4 && *std::max_element(degrees.begin(), degrees.end()) == 7);
    i64 wsum = 0;
    for (i64 d : degrees) wsum += d * (d - 1) / 2;
    py::require(sum(degrees) == 122 && wsum == 286);
    {
        std::map<i64, i64> caps;
        for (i64 d : {4, 5, 6}) caps[d] = 13 - floors.at({(int)(21 - d), 4});
        py::require(caps == std::map<i64, i64>({{4, 2}, {5, 4}, {6, 6}}));
    }
    i64 four_count = count_of(degrees, 4), anchors = count_of(degrees, 7);
    py::require((anchors == 2 && four_count == 4) || (anchors == 3 && four_count == 3) || (anchors == 4 && four_count == 2));
    i64 attempted = 0;
    std::vector<std::vector<i64>> feasible;
    for (i64 attached_fours = 0; attached_fours <= four_count; ++attached_fours)
        for (i64 one = 0; one < 13; ++one)
            for (i64 two = 0; two < 13 - one; ++two) {
                i64 three = 12 - one - two;
                ++attempted;
                if (2 * one + two != 5) continue;
                i64 remaining_fours = four_count - attached_fours;
                if (remaining_fours > two) continue;
                if (4 * remaining_fours > 8 - attached_fours + one) continue;
                if (2 * three > 2 * (8 - attached_fours)) continue;
                feasible.push_back({attached_fours, one, two, three});
            }
    std::string reason;
    if (anchors == 4) {
        py::require(61 - 2 * 7 < edge_floor20);
        py::require(4 * (7 - 3) > 22 - 4 - 2 - four_count);
        reason = "K4 anchors need 16 distinct outside neighbors and have at most 14";
    } else {
        py::require(feasible.empty());
        reason = "four-center leaves and incidence-three attachment capacity contradict the incidence census";
    }
    js::Value out = jv::obj();
    out.set("degrees", jv::ints(degrees));
    out.set("integer_patterns_tested", jv::i(attempted));
    js::Value f = jv::arr();
    for (const auto& row : feasible) f.push(jv::ints(row));
    out.set("residual_patterns_before_K4", f);
    out.set("reason", jv::s(reason));
    out.set("only_free_part", jv::s("two adjacent free fives with four bearing neighbors each"));
    return out;
}

static StarShape star_of(i64 order, const std::vector<std::pair<i64, i64>>& edge_list, const std::vector<i64>& ambient, const std::vector<i64>& ext) {
    StarShape none;
    if (order != 4 && order != 5) return none;
    std::set<std::pair<i64, i64>> edges(edge_list.begin(), edge_list.end());
    std::vector<i64> centers;
    for (i64 vertex = 0; vertex < order; ++vertex) {
        std::set<std::pair<i64, i64>> star;
        for (i64 other = 0; other < order; ++other)
            if (other != vertex) star.insert({std::min(vertex, other), std::max(vertex, other)});
        if (edges == star) centers.push_back(vertex);
    }
    if (centers.size() != 1) return none;
    i64 center = centers[0];
    i64 degree = ambient.at(center);
    if ((degree != 4 && degree != 5) || ext.at(center) != degree - order + 1) return none;
    for (i64 leaf = 0; leaf < order; ++leaf)
        if (leaf != center && (ambient.at(leaf) != 5 || ext.at(leaf) != 4)) return none;
    StarShape s;
    s.found = true;
    s.leaves = order - 1;
    s.degree = degree;
    return s;
}

StarShape star_shape(const FreeCase& c) { return star_of(c.u, c.u_edges, c.ambient, c.ext); }

StarShape star_shape(const js::Value& c) {
    std::vector<std::pair<i64, i64>> edges;
    for (const js::Value& e : c.at("u_edges").arr) edges.push_back({e.at(0).as_i64(), e.at(1).as_i64()});
    std::vector<i64> ambient, ext;
    for (const js::Value& x : c.at("ambient").arr) ambient.push_back(x.as_i64());
    for (const js::Value& x : c.at("ext").arr) ext.push_back(x.as_i64());
    return star_of(c.at("u").as_i64(), edges, ambient, ext);
}

i64 neighborhood_floor(i64 bearing_degree, i64 large_count, i64 threshold) {
    if (large_count == 0) return bearing_degree - 1;
    if (large_count == 1) return threshold + bearing_degree - 2;
    return threshold * (large_count - 1) + bearing_degree - large_count;
}

i64 neighborhood_capacity(i64 bearing_degree, i64 triangle_budget, i64 threshold) {
    i64 best = 0;
    for (i64 count = 0; count <= bearing_degree; ++count)
        if (neighborhood_floor(bearing_degree, count, threshold) <= triangle_budget) best = std::max(best, count);
    return best;
}

i64 control_capacities() {
    i64 controls = 0;
    for (i64 degree = 2; degree < 8; ++degree)
        for (i64 large_count = 0; large_count <= degree; ++large_count)
            for (i64 threshold = 2; threshold < 7; ++threshold) {
                std::vector<i64> req;
                for (i64 index = 0; index < degree; ++index) req.push_back(index < large_count ? threshold : 1);
                i64 total = sum(req), exact = INT64_MAX;
                for (i64 l = 0; l < degree; ++l)
                    for (i64 r = l + 1; r < degree; ++r) exact = std::min(exact, total - std::min(req[l], req[r]));
                py::require(neighborhood_floor(degree, large_count, threshold) == exact);
                ++controls;
            }
    return controls;
}

js::Value star_numeric_proof(i64 leaves, i64 center_degree, const Floors& minima) {
    py::require((leaves == 3 || leaves == 4) && (center_degree == 4 || center_degree == 5));
    i64 total = 39, bearing = 21 - leaves;
    js::Value out = jv::obj();
    if (leaves == 4) {
        py::require(bearing == 17 && bearing + 4 * 4 < total);
        out.set("reason", jv::s("at most four unhit bearing vertices, all incidences at most five"));
        out.set("maximum_incidence", jv::i(33));
        return out;
    }
    py::require(minima.at({9, 2}) == 13);
    i64 budget = 13 - minima.at({(int)(21 - center_degree), 4});
    i64 z_count = center_degree - leaves;
    js::Value cases = jv::arr();
    for (i64 uni : {10, 11, 12}) {
        i64 surplus = total - uni - budget - 3 * (bearing - uni - z_count);
        py::require(surplus >= 6);
        i64 duplicates = 12 - uni, capacity;
        if (duplicates <= 1) {
            capacity = 0;
        } else {
            py::require(duplicates == 2);
            i64 triple = INT64_MIN;
            for (auto [degree, neighbor_cap] : {std::make_pair<i64, i64>(5, 4), std::make_pair<i64, i64>(6, 5)})
                triple = std::max(triple, (neighbor_cap - 3) * neighborhood_capacity(degree - 3, 13 - minima.at({(int)(21 - degree), 4}), 4));
            i64 dbl = neighborhood_capacity(6 - 2, 6, 4);
            py::require(triple == 4 && dbl == 2);
            capacity = std::max(triple, dbl);
        }
        py::require(capacity < surplus);
        js::Value c = jv::obj();
        c.set("unique_saturated_neighbors", jv::i(uni));
        c.set("required_incidence_surplus", jv::i(surplus));
        c.set("maximum_surplus", jv::i(capacity));
        cases.push(c);
    }
    out.set("reason", jv::s("unhit bearing incidence exceeds double/triple attachment capacity"));
    out.set("cases", cases);
    return out;
}

}  // namespace d4g
