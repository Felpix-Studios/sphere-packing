// Steps 09 to 16 and 23 of the D4 package check.
#include <algorithm>
#include <functional>
#include <iostream>
#include <set>

#include "arbx.hpp"
#include "catalog.hpp"
#include "fpart.hpp"
#include "jx.hpp"
#include "paths.hpp"
#include "steps.hpp"

namespace d4g {

namespace {

using SeedMap = std::map<std::pair<int, int>, i64>;

SeedMap seed_map(const std::string& table) {
    SeedMap m;
    for (const Seed& s : seeds_of(table)) m[{s.size, s.alpha}] = s.value;
    return m;
}

// Python `argparse` for the single option --seed {9,10}; anything else exits 2.
bool parse_seed(const std::vector<std::string>& args, int& seed) {
    seed = 9;
    for (size_t i = 0; i < args.size(); ++i) {
        std::string a = args[i], value;
        if (a == "--seed") {
            if (i + 1 >= args.size()) return false;
            value = args[++i];
        } else if (a.rfind("--seed=", 0) == 0) {
            value = a.substr(7);
        } else {
            return false;
        }
        if (value != "9" && value != "10") return false;
        seed = std::stoi(value);
    }
    return true;
}

std::vector<i64> ints_of(const js::Value& v) {
    std::vector<i64> out;
    for (const js::Value& x : v.arr) out.push_back(x.as_i64());
    return out;
}

}  // namespace

// ---------------------------------------------------------------------------------------
// step 09: check_d4_tables.py

int step09(const std::vector<std::string>&) {
    const SeedMap S9 = {{{9, 2}, 13}, {{10, 3}, 4}, {{13, 3}, 15}, {{14, 4}, 4}, {{15, 4}, 7}, {{16, 4}, 6}};
    SeedMap S10 = {{{9, 2}, 13}, {{10, 3}, 4}, {{12, 3}, 10}, {{13, 3}, 16}, {{14, 4}, 4}, {{15, 4}, 7}, {{16, 4}, 6}};
    SeedMap S11 = S10;
    S11[{11, 3}] = 7;
    static const std::set<std::tuple<int, int, i64>> SAT_CHECKED = {{9, 2, 13}, {10, 3, 4}, {11, 3, 7}, {12, 3, 10}, {14, 4, 4}, {15, 4, 7},
                                                                    {16, 4, 6}, {13, 3, 15}, {13, 3, 16}, {16, 4, 9}, {17, 4, 11}};
    for (const SeedMap* seeds : {&S9, (const SeedMap*)&S10, (const SeedMap*)&S11})
        for (const auto& [k, q] : *seeds) py::require(SAT_CHECKED.count({k.first, k.second, q}) > 0, "seed without a SAT check");
    py::require(seed_map("v10") == S10 && seed_map("v9") == S9 && SEEDS10 == S10, "producer seeds");
    py::require(Induction(22, 5, {}).lower == make_table("unseeded").lower, "unseeded table");
    py::require(Induction(22, 5, S9).lower == make_table("v9").lower, "ninth table");
    py::require(Induction(22, 5, S10).lower == make_table("v10").lower, "tenth table");
    HullTable ninth = make_table("v9");
    for (const char* name : {"v6", "v7", "v8"}) {
        HullTable weaker = make_table(name);
        py::require(weaker.lower.size() == ninth.lower.size(), name);
        for (const auto& [k, v] : weaker.lower) {
            auto it = ninth.lower.find(k);
            py::require(it != ninth.lower.end() && it->second >= v, name);
        }
    }
    Propagated p = propagate();
    py::require(Induction(22, 5, S11).lower == p.table.lower, "eleventh table");
    std::cout << "D4_TRIANGLE_TABLES_FROM_SEEDS_PASS: unseeded, ninth, tenth and eleventh tables rebuilt from 0, 6, 7 and 8 SAT-checked "
                 "seeds; sixth to eighth tables dominated by the ninth\n"
              << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 10: check_d4_catalog.py

namespace {

struct Small {   // neighbours of a graph on n vertices as bit masks
    int n;
    std::vector<unsigned> nb;
};

using Inv = std::vector<std::pair<int, std::vector<int>>>;

Inv invariant(const Small& g) {
    std::vector<int> degree(g.n);
    for (int u = 0; u < g.n; ++u) degree[u] = bit_count(g.nb[u]);
    Inv inv;
    for (int u = 0; u < g.n; ++u) {
        std::vector<int> nd;
        for (int v = 0; v < g.n; ++v)
            if (g.nb[u] >> v & 1) nd.push_back(degree[v]);
        std::sort(nd.begin(), nd.end());
        inv.push_back({degree[u], nd});
    }
    std::sort(inv.begin(), inv.end());
    return inv;
}

bool isomorphic(const Small& a, const Small& b, const Inv& ia, const Inv& ib) {
    int n = a.n;
    if (ia != ib) return false;
    std::vector<int> da(n), db(n);
    for (int u = 0; u < n; ++u) {
        da[u] = bit_count(a.nb[u]);
        db[u] = bit_count(b.nb[u]);
    }
    std::vector<int> order(n);
    for (int i = 0; i < n; ++i) order[i] = i;
    std::stable_sort(order.begin(), order.end(), [&](int x, int y) { return -da[x] < -da[y]; });
    std::vector<int> image(n, -1);
    unsigned used = 0;
    std::vector<int> assigned;
    std::function<bool(int)> extend = [&](int i) {
        if (i == n) return true;
        int u = order[i];
        for (int v = 0; v < n; ++v) {
            if ((used >> v & 1) || db[v] != da[u]) continue;
            bool ok = true;
            for (int w : assigned)
                if (((a.nb[u] >> w) & 1) != ((b.nb[v] >> image[w]) & 1)) {
                    ok = false;
                    break;
                }
            if (!ok) continue;
            image[u] = v;
            used |= 1u << v;
            assigned.push_back(u);
            if (extend(i + 1)) return true;
            assigned.pop_back();
            image[u] = -1;
            used &= ~(1u << v);
        }
        return false;
    };
    return extend(0);
}

}  // namespace

int step10(const std::vector<std::string>&) {
    Catalog cat = load_catalog();
    std::vector<std::vector<Small>> graphs;
    for (const CatalogLevel& L : cat.levels) {
        std::vector<Small> level;
        for (const auto& adj : L.graphs) level.push_back({(int)adj.size(), adj});
        graphs.push_back(level);
    }
    // valid(): triangle free and every 5 vertices contain an edge
    for (const auto& level : graphs)
        for (const Small& g : level) {
            int n = g.n;
            for (int u = 0; u < n; ++u)
                for (int v = 0; v < n; ++v)
                    if ((g.nb[u] >> v & 1) && (g.nb[u] & g.nb[v])) throw py::AssertionError("invalid listed graph");
            if (n >= 5) {
                int idx[5];
                for (int i = 0; i < 5; ++i) idx[i] = i;
                while (true) {
                    bool edge = false;
                    for (int a = 0; a < 5 && !edge; ++a)
                        for (int b = a + 1; b < 5 && !edge; ++b) edge = g.nb[idx[a]] >> idx[b] & 1;
                    py::require(edge, "invalid listed graph");
                    int i = 4;
                    while (i >= 0 && idx[i] == n - 5 + i) --i;
                    if (i < 0) break;
                    ++idx[i];
                    for (int j = i + 1; j < 5; ++j) idx[j] = idx[j - 1] + 1;
                }
            }
        }
    std::vector<std::vector<Inv>> invs;
    for (const auto& level : graphs) {
        std::vector<Inv> row;
        for (const Small& g : level) row.push_back(invariant(g));
        invs.push_back(row);
    }
    for (size_t l = 0; l < graphs.size(); ++l)
        for (size_t x = 0; x < graphs[l].size(); ++x)
            for (size_t y = x + 1; y < graphs[l].size(); ++y)
                py::require(!isomorphic(graphs[l][x], graphs[l][y], invs[l][x], invs[l][y]), "duplicate listed graph");
    i64 extensions = 0;
    for (size_t n = 1; n < graphs.size(); ++n) {
        for (const Small& parent : graphs[n - 1]) {
            int m = (int)n - 1;
            std::vector<unsigned> fours;
            for (int a = 0; a < m; ++a)
                for (int b = a + 1; b < m; ++b)
                    for (int c = b + 1; c < m; ++c)
                        for (int d = c + 1; d < m; ++d) {
                            int vs[4] = {a, b, c, d};
                            bool edge = false;
                            for (int x = 0; x < 4 && !edge; ++x)
                                for (int y = x + 1; y < 4 && !edge; ++y) edge = parent.nb[vs[x]] >> vs[y] & 1;
                            if (!edge) fours.push_back((1u << a) | (1u << b) | (1u << c) | (1u << d));
                        }
            for (int size = 0; size <= 4; ++size) {
                if (size > m) continue;
                std::vector<int> idx(size);
                for (int i = 0; i < size; ++i) idx[i] = i;
                bool more = true;
                while (more) {
                    unsigned mask = 0;
                    for (int v : idx) mask |= 1u << v;
                    bool skip = false;
                    for (int u : idx)
                        if (parent.nb[u] & mask) skip = true;
                    if (!skip)
                        for (unsigned s : fours)
                            if (!(s & mask)) {
                                skip = true;
                                break;
                            }
                    if (!skip) {
                        Small child;
                        child.n = m + 1;
                        for (int u = 0; u < m; ++u) child.nb.push_back(parent.nb[u] | ((mask >> u & 1) ? (1u << m) : 0u));
                        child.nb.push_back(mask);
                        ++extensions;
                        Inv ic = invariant(child);
                        bool found = false;
                        for (size_t k = 0; k < graphs[n].size() && !found; ++k) found = isomorphic(child, graphs[n][k], ic, invs[n][k]);
                        py::require(found, "extension has no listed isomorphic graph");
                    }
                    int i = size - 1;
                    while (i >= 0 && idx[i] == m - size + i) --i;
                    if (i < 0) {
                        more = false;
                    } else {
                        ++idx[i];
                        for (int j = i + 1; j < size; ++j) idx[j] = idx[j - 1] + 1;
                    }
                }
            }
        }
    }
    std::vector<i64> counts;
    for (const auto& level : graphs) counts.push_back((i64)level.size());
    js::Value out = jv::obj();
    out.set("status", jv::s("D4_CATALOG_COMPLETE_INDEPENDENT_PASS"));
    out.set("representatives_by_n", jv::ints(counts));
    out.set("extensions_checked", jv::i(extensions));
    std::cout << dumps2(out) << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 11: D4/freepart.py --seed 9

int step11(const std::vector<std::string>& args) {
    const Paths& P = paths();
    int seed;
    if (!parse_seed(args, seed)) {
        std::cerr << "usage: d4graph step11 [-h] [--seed {9,10}]\n";
        return 2;
    }
    Catalog cat = load_catalog();
    HullTable table = make_table(seed == 9 ? "v9" : "v10");
    std::vector<i64> hered = hereditary();
    py::require(hered.at(20) == 48 && hered.at(21) == 54 && 62 - 8 - 7 < 48);
    std::string value = digest(table.lower);
    py::require(value == (seed == 9 ? "80c7fb4c794e4bbd4aa325e3870cb8342e077a28d5422f81b9d8bbd182ec5df5"
                                    : "fd3d925f770024e44b7f991ced3882d3e7eafd82b30d208b9a65156d79a151ad"),
                "triangle table digest");
    js::Value catalog_receipt = catalog_verify(cat);
    py::require(catalog_receipt.at("total_exact_maps").as_i64() == 10089);
    js::Value reconstruction = read_json(util::join(P.G4, "reconstruction.json"));
    py::require(reconstruction.at("status").as_str() == "RECONSTRUCTED_PRICE_AND_EIGHT_SCOPED_EXCLUSIONS_PASS");
    std::vector<js::Value> profiles;
    std::set<std::tuple<i64, i64, i64, std::vector<i64>>> keys;
    static const std::set<std::tuple<i64, i64, i64>> CONTEXTS = {{61, 280, 12}, {61, 281, 12}, {62, 306, 12}, {62, 307, 12}};
    for (const js::Value& row : reconstruction.at("cheaper_profiles").arr) {
        std::tuple<i64, i64, i64> k3 = {row.at("E").as_i64(), row.at("W").as_i64(), row.at("T").as_i64()};
        if (CONTEXTS.count(k3)) {
            profiles.push_back(row);
            keys.insert({std::get<0>(k3), std::get<1>(k3), std::get<2>(k3), ints_of(row.at("degrees"))});
        }
    }
    py::require(profiles.size() == 8 && keys.size() == 8);
    js::Value results = cover_rows(profiles, table.lower, cat);
    std::map<i64, i64> caps = {{5, 3}};
    {
        std::vector<unsigned> adj2 = {2, 1};   // adjacency [2, 1]: the two free fives are adjacent
        std::vector<unsigned> adj0 = {0, 0};
        py::require(saturated_eight(61, {8, 7, 7, 7, 7, 7, 7, 7}, {5, 5}, {3, 3}, adj2, caps).is_null());
        py::require(saturated_eight(62, {8, 7, 7, 7, 7, 7, 7, 7}, {5, 5}, {3, 2}, adj2, caps).is_null());
        py::require(saturated_eight(62, {8, 7, 7, 7, 7, 7, 7, 7}, {5, 5}, {3, 3}, adj0, caps).is_null());
    }
    i64 zero_survivor = 0;
    for (const js::Value& row : results.arr) {
        bool none = row.at("surviving_free_parts").arr.empty();
        zero_survivor += none ? 1 : 0;
        if (row.at("E").as_i64() == 62) py::require(none);
    }
    js::Value out = jv::obj();
    out.set("status", jv::s("COMPLETE_T12_NECESSARY_FREE_PART_COVERS_CHECKED"));
    out.set("triangle_table", jv::i(seed));
    out.set("triangle_table_digest", jv::s(value));
    out.set("seed10_needs_fresh_replay_if_used", jv::b(seed == 10));
    out.set("catalog", catalog_receipt);
    out.set("results", results);
    out.set("zero_survivor_profiles", jv::i(zero_survivor));
    std::cout << dumps2(out) << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 12: D4/w286_cover.py

int step12(const std::vector<std::string>&) {
    const Paths& P = paths();
    Catalog cat = load_catalog();
    js::Value catalog_data = catalog_verify(cat);
    HullTable table = make_table("v9");
    Floors floors = floors_by_order(table.lower);
    for (i64 d : {4, 5, 6}) {
        i64 want = d == 4 ? 2 : d == 5 ? 4 : 6;
        py::require(13 - floors.at({(int)(21 - d), 4}) == want);
    }
    py::require(5 * 4 < 3 * 13 && floors.at({14, 4}) > 0);
    js::Value v32 = read_json(util::join(P.G4, "reconstruction.json"));
    std::vector<const js::Value*> obligations;
    std::set<std::vector<i64>> distinct;
    for (const js::Value& row : v32.at("cheaper_profiles").arr)
        if (row.at("E").as_i64() == 61 && row.at("W").as_i64() == 286 && row.at("T").as_i64() == 13) {
            obligations.push_back(&row);
            distinct.insert(ints_of(row.at("degrees")));
        }
    py::require(obligations.size() == 4 && distinct.size() == 4);
    js::Value findings = jv::arr();
    for (const js::Value* row : obligations) {
        std::vector<i64> degrees = ints_of(row->at("degrees"));
        py::require(degrees.size() == 22 && *std::min_element(degrees.begin(), degrees.end()) == 4 &&
                    *std::max_element(degrees.begin(), degrees.end()) == 7);
        i64 w = 0;
        for (i64 d : degrees) w += d * (d - 1) / 2;
        py::require(sum(degrees) == 122 && w == 286);
        for (i64 d : pyset_order(degrees))
            py::require(std::min(13 - floors.at({(int)(21 - d), 4}), 13 - table.lower.at({21, 5, (int)(61 - d)})) < 6);
        py::require(4 * count_of(degrees, 4) > count_of(degrees, 6));
        CoverResult cr = free_part_cover(table.lower, degrees, cat);
        py::require(cr.Q == floors && cr.counts.get("cases") == (i64)cr.cases.size());
        py::require(cr.counts.get("assignments") ==
                    cr.counts.get("degree_rejected") + cr.counts.get("union_rejected") + (i64)cr.cases.size());
        py::require(cr.cases.at(0).u == 0);
        for (size_t i = 1; i < cr.cases.size(); ++i) py::require(cr.cases[i].u != 0);
        js::Value f = jv::obj();
        f.set("degrees", jv::ints(degrees));
        f.set("required_degree_six_leaves_when_U_empty", jv::i(4 * count_of(degrees, 4)));
        f.set("available_degree_six_vertices", jv::i(count_of(degrees, 6)));
        f.set("empty_U_excluded", jv::b(true));
        js::Value cc = jv::obj();
        for (const auto& [k, v] : cr.counts.items) cc.set(k, jv::i(v));
        f.set("cover_counts", cc);
        f.set("nonempty_cases", jv::i((i64)cr.cases.size() - 1));
        f.set("first_nonempty_case", cr.cases.size() > 1 ? cr.cases[1].to_json() : jv::null());
        f.set("full_profile_excluded", jv::b(cr.cases.size() <= 1));
        findings.push(f);
    }
    js::Value out = jv::obj();
    out.set("status", jv::s("EXACT_W286_EMPTY_FREE_PART_EXCLUSIONS_AND_NONEMPTY_COVERS"));
    out.set("context", jv::ints({61, 286, 13}));
    out.set("table_digest", jv::s(digest(table.lower)));
    out.set("cover_source",
            jv::s("<repo>/work/completed/2026-11-25-checkpoint8-verification/input/continuation_20261124/D4/t13_W287_freepart_cover.py"));
    out.set("catalog_maps", catalog_data.at("total_exact_maps"));
    out.set("profiles", findings);
    std::cout << dumps2(out) << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 13: D4/seed11.py

int step13(const std::vector<std::string>&) {
    Propagated p = propagate();
    Floors before = floors_by_order(p.base.lower), after = floors_by_order(p.table.lower);
    py::require(before.at({11, 3}) == 6 && after.at({11, 3}) == 7);
    js::Value changes = jv::arr();
    for (const auto& [key, value] : before)
        if (after.at(key) > value) {
            js::Value c = jv::obj();
            c.set("n", jv::i(key.first));
            c.set("alpha", jv::i(key.second));
            c.set("old", jv::i(value));
            c.set("new", jv::i(after.at(key)));
            changes.push(c);
        }
    i64 changed = 0;
    for (const auto& [k, old] : p.base.lower) changed += p.table.lower.at(k) > old ? 1 : 0;
    js::Value out = jv::obj();
    out.set("status", jv::s("RECONSTRUCTED_Q11_SEED_PROPAGATION_PASS"));
    out.set("old_table_digest", jv::s(digest(p.base.lower)));
    out.set("new_table_digest", jv::s(digest(p.table.lower)));
    out.set("entries", jv::i((i64)p.table.lower.size()));
    out.set("changed_entries", jv::i(changed));
    out.set("changed_unconditional_floors", changes);
    out.set("seed", jv::s("q11.json"));
    out.set("no_new_packing_credit", jv::b(true));
    std::cout << dumps2(out) << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 14: D4/shape_caps.py

int step14(const std::vector<std::string>&) {
    const Paths& P = paths();
    Catalog cat = load_catalog();
    Propagated p = propagate();
    const Lower& table = p.table.lower;
    Floors minima = floors_by_order(table);
    py::require(minima.at({14, 4}) == 4 && minima.at({15, 4}) == 7 && minima.at({16, 4}) == 9 && minima.at({17, 4}) == 11);
    py::require(table.at({21, 5, 61 - 6}) == 8 && table.at({21, 5, 61 - 7}) == 9);
    py::require(hereditary().at(20) == 48);
    i64 controls = control_capacities();
    py::require(controls == 165);
    js::Value proofs = jv::obj();
    for (i64 leaves : {3, 4})
        for (i64 degree : {4, 5})
            proofs.set(std::to_string(leaves) + "," + std::to_string(degree), star_numeric_proof(leaves, degree, minima));
    js::Value source = read_json(util::join(P.G4, "w286-cover.json"));
    py::require(js::equal(source.at("context"), jv::ints({61, 286, 13})));
    js::Value prior = read_json(util::join(P.G4, "w286-two-anchor-v2/uncovered.json")).at("necessary_pattern");
    {
        StarShape s = star_shape(prior);
        py::require(s.found && s.leaves == 3 && s.degree == 4);
        js::Value cut = prior;
        js::Value edges = jv::arr();
        const js::Value& all = prior.at("u_edges");
        for (size_t i = 0; i + 1 < all.arr.size(); ++i) edges.push(all.arr[i]);
        cut.set("u_edges", edges);
        py::require(!star_shape(cut).found);
    }
    js::Value results = jv::arr();
    for (const js::Value& row : source.at("profiles").arr) {
        std::vector<i64> degrees = ints_of(row.at("degrees"));
        CoverResult cr = free_part_cover(table, degrees, cat);
        py::require(cr.Q == minima && cr.counts.get("cases") == (i64)cr.cases.size());
        std::map<std::pair<i64, i64>, i64> groups;
        js::Value k2 = jv::arr(), stars = jv::arr();
        js::Value first = jv::null();
        i64 k2_count = 0, star_count = 0, group_total = 0;
        for (size_t index = 0; index < cr.cases.size(); ++index) {
            const FreeCase& c = cr.cases[index];
            if (!c.u) continue;
            StarShape shape = star_shape(c);
            if (shape.found) {
                js::Value s = jv::obj();
                s.set("case", jv::i((i64)index));
                s.set("center_degree", jv::i(shape.degree));
                s.set("leaves", jv::i(shape.leaves));
                s.set("case_data", c.to_json());
                stars.push(s);
                ++star_count;
            } else if (k2_covers(c)) {
                k2.push(jv::i((i64)index));
                ++k2_count;
            } else {
                ++groups[{c.u, c.catalog_graph}];
                ++group_total;
                if (first.is_null()) {
                    first = jv::obj();
                    first.set("case", jv::i((i64)index));
                    first.set("case_data", c.to_json());
                }
            }
        }
        py::require(1 + k2_count + star_count + group_total == (i64)cr.cases.size());
        js::Value shapes = jv::arr();
        for (const auto& [key, amount] : groups) {
            js::Value s = jv::obj();
            s.set("u", jv::i(key.first));
            s.set("catalog_index", jv::i(key.second));
            s.set("ambient_assignments", jv::i(amount));
            shapes.push(s);
        }
        js::Value r = jv::obj();
        r.set("degrees", jv::ints(degrees));
        js::Value cc = jv::obj();
        for (const auto& [k, v] : cr.counts.items) cc.set(k, jv::i(v));
        r.set("cover_counts", cc);
        r.set("resolved_empty", jv::i(1));
        r.set("K2_indices", k2);
        r.set("excluded_stars", stars);
        r.set("remaining_by_shape", shapes);
        r.set("remaining_nonempty", jv::i(group_total));
        r.set("first_remaining", first);
        results.push(r);
    }
    js::Value out = jv::obj();
    out.set("status", jv::s("EXACT_W286_SHAPE_GROUPS_AND_STAR_EXCLUSIONS_CHECKED"));
    out.set("context", jv::ints({61, 286, 13}));
    out.set("one_triangle_capacity_controls", jv::i(controls));
    out.set("star_proofs", proofs);
    out.set("profiles", results);
    std::cout << dumps2(out) << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 15: D4/k2_analytic.py

int step15(const std::vector<std::string>&) {
    const Paths& P = paths();
    HullTable table = make_table("v9");
    Floors minima = floors_by_order(table.lower);
    js::Value source = read_json(util::join(P.G4, "w286-cover.json"));
    py::require(js::equal(source.at("context"), jv::ints({61, 286, 13})));
    js::Value old = read_json(util::join(P.G4, "w286-two-anchor-v1/uncovered.json")).at("necessary_pattern");
    py::require(k2_covers(old));
    {
        js::Value a = old;
        a.set("ambient", jv::ints({4, 5}));
        py::require(!k2_covers(a));
        js::Value b = old;
        b.set("u_edges", jv::arr());
        py::require(!k2_covers(b));
    }
    py::require(table.lower.at({21, 5, 54}) == 9 && minima.at({17, 4}) == 11 && minima.at({16, 4}) == 9 && minima.at({15, 4}) == 7);
    i64 edge_floor20 = hereditary().at(20);
    js::Value cases = jv::arr();
    i64 n_cases = 0;
    for (const js::Value& row : source.at("profiles").arr)
        if (!truthy(row.at("full_profile_excluded"))) {
            cases.push(check_profile(ints_of(row.at("degrees")), edge_floor20, minima));
            ++n_cases;
        }
    py::require(n_cases == 3);
    js::Value out = jv::obj();
    out.set("status", jv::s("EXACT_K2_FREE_PART_EXCLUDED_IN_THREE_W286_PROFILES"));
    out.set("context", source.at("context"));
    out.set("negative_shape_controls", jv::i(2));
    out.set("profiles", cases);
    std::cout << dumps2(out) << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 16: check_d4_matching.py

int step16(const std::vector<std::string>&) {
    const Paths& P = paths();
    Propagated p = propagate();
    Floors floors = floors_by_order(p.table.lower);
    js::Value raw = read_json(util::join(P.G4, "w286-two-anchor-batch-v1/residuals.json"));
    const js::Value* row = nullptr;
    i64 matches = 0;
    for (const js::Value& entry : raw.at("cases").arr)
        if (js::equal(entry.at("case"), jv::i(6))) {
            row = &entry;
            ++matches;
        }
    py::require(matches == 1, "exactly one case 6");
    const js::Value& c = row->at("necessary_pattern");
    py::require(js::equal(raw.at("context"), jv::ints({61, 286, 13})) && c.at("u").as_i64() == 4 && c.at("T").as_i64() == 13);
    py::require(js::equal(c.at("ambient"), jv::ints({5, 5, 5, 5})) && js::equal(c.at("ext"), jv::ints({4, 4, 4, 4})));
    const js::Value& edges = c.at("u_edges");
    py::require(edges.arr.size() == 2);
    std::vector<i64> points;
    for (const js::Value& e : edges.arr) {
        py::require(e.arr.size() == 2);
        for (const js::Value& x : e.arr) points.push_back(x.as_i64());
    }
    std::sort(points.begin(), points.end());
    py::require(points == std::vector<i64>({0, 1, 2, 3}));
    std::vector<i64> hdeg = ints_of(c.at("hdeg"));
    py::require(hdeg.size() == 18);
    for (i64 d : hdeg) py::require(d >= 4 && d <= 7);
    py::require(13 - floors.at({16, 4}) == 4 && floors.at({12, 3}) + 4 > 13);
    for (i64 degree : {4, 5, 6}) py::require(5 + (degree - 2) - 2 > 13 - floors.at({(int)(21 - degree), 4}));
    i64 best = INT64_MIN;
    for (i64 doubles = 0; doubles < 5; ++doubles) best = std::max(best, 16 - doubles + 4 * (2 + doubles));
    py::require(best == 36 && best < 3 * c.at("T").as_i64());
    js::Value out = jv::obj();
    out.set("status", jv::s("SATURATED_2K2_EXCLUDED"));
    out.set("representative", row->at("case"));
    out.set("labeled_assignments", row->at("labeled_assignments"));
    out.set("maximum_incidence", jv::i(best));
    out.set("required_incidence", jv::i(3 * c.at("T").as_i64()));
    out.set("q12_3", jv::i(floors.at({12, 3})));
    std::cout << dumps2(out) << std::flush;
    return 0;
}

// ---------------------------------------------------------------------------------------
// step 23: checkpoint8-verification/endpoints.py 4

namespace {

py::Q exact_of(const js::Value& v) {   // endpoints.exact: int, str or Fraction only
    py::require(v.is_int() || v.is_str(), "non-exact value");
    return fraction_of(v);
}
py::Arb ball_of(const py::Q& q) { return py::Arb::from_fmpq(py::Q::parse(q.str())); }
py::Arb ball_of(const js::Value& v) { return ball_of(exact_of(v)); }

}  // namespace

int step23(const std::vector<std::string>& args) {
    const Paths& P = paths();
    py::ctx.prec = 400;
    i64 dimension = 4;
    if (!args.empty()) {
        try {
            size_t used = 0;
            dimension = std::stoll(args[0], &used);
            if (used != args[0].size()) throw std::invalid_argument("x");
        } catch (...) {
            std::cerr << "ValueError: invalid literal for int()\n";
            return 1;
        }
    }
    if (dimension != 4) {
        std::cerr << "only dimension 4 is checkable from this package\n";
        return 1;
    }
    // terminal('d4')
    js::Value record = read_json_strict(util::join(P.prior, "d4/job.json"));
    py::require(record.at("status").as_str() == "PASS" && record.at("returncode").is_int() && record.at("returncode").as_i64() == 0);
    py::require(record.at("reason").is_null());
    {
        std::string outer = util::read_file(util::join(P.prior, "d4.outer"));
        while (!outer.empty() && (outer.back() == '\n' || outer.back() == '\r')) outer.pop_back();
        size_t nl = outer.rfind('\n');
        std::string last = nl == std::string::npos ? outer : outer.substr(nl + 1);
        const std::string tail = "stop=[] native_exit=0";
        py::require(last.size() >= tail.size() && last.compare(last.size() - tail.size(), tail.size(), tail) == 0);
        const js::Value& command = record.at("command");
        py::require(command.is_array());
        for (const js::Value& item : command.arr) {
            py::require(item.is_str());
            py::require(item.as_str().rfind("-O", 0) != 0, "optimized Python strips assertions");
        }
    }
    js::Value graph = read_json_strict(util::join(P.fresh, "result.json"));
    js::Value frozen = read_json_strict(util::join(P.cont, "v32_census/result.json"));
    for (const char* key : {"status", "counts", "contexts", "native", "new_credit", "minimum_survivors", "weights"})
        py::require(js::equal(graph.at(key), frozen.at(key)), key);
    py::require(graph.at("proof_reuse").at("mode").as_str() == "fresh" && graph.at("proof_reuse").at("reused_receipt_names").arr.empty());
    py::require(graph.at("contexts").as_i64() == 623 && js::equal(graph.at("native"), jv::ints({623, 1834, 1514, 320})));
    py::require(graph.at("counts").at("survives").as_i64() == 76 && graph.at("minimum_survivors").size() == 3);
    js::Value old = read_json_strict(util::join(P.base, "D4_final_reassembly.json"));
    js::Value prior = read_json_strict(util::join(P.work, "completed/2026-11-24-optimization-audit/d4resume/proof/D4_final_reassembly.json"));
    js::Value result = read_json_strict(util::join(P.prior, "d4/final.json"));
    std::string compact = util::join(P.work, "active/2026-11-25-checkpoint-8-intake/D4_D5_D6_Verified_Results_Checkpoint_8");
    js::Value archived = read_json_strict(util::join(compact, "D4_ACCEPTED_RESULT.json"));
    for (const char* key : {"status", "branches", "cert_sha256", "new_union_cap"}) py::require(js::equal(old.at(key), prior.at(key)), key);
    for (const char* key : {"status", "branches", "counts27", "new_radial_counts27", "cert_sha256", "extra22_graph_credit", "new_union_cap", "prefix25"})
        py::require(js::equal(result.at(key), archived.at(key)), key);
    py::require(result.at("status").as_str() == "PASS" && js::equal(result.at("cert_sha256"), prior.at("cert_sha256")));
    py::require(fraction_of(result.at("extra22_graph_credit")) == fraction_of(graph.at("new_credit")) - fraction_of(graph.at("old_credit")));
    struct Ranked {
        py::Q loss;
        std::string group, name;
    };
    std::vector<Ranked> ranked;
    const js::Value& branches = result.at("branches");
    for (size_t i = 0; i < branches.keys.size(); ++i)
        for (size_t j = 0; j < branches.vals[i].keys.size(); ++j)
            ranked.push_back({fraction_of(branches.vals[i].vals[j]), branches.keys[i], branches.vals[i].keys[j]});
    std::sort(ranked.begin(), ranked.end(), [](const Ranked& a, const Ranked& b) {   // sorted(..., reverse=True) on (loss, group, name)
        if (a.loss != b.loss) return a.loss > b.loss;
        if (a.group != b.group) return a.group > b.group;
        return a.name > b.name;
    });
    py::require(ranked.size() == 17 && result.at("counts27").size() == 26 && result.at("new_radial_counts27").size() == 26);
    py::require(ranked[0].loss == fraction_of(result.at("new_union_cap")) && ranked[0].loss < fraction_of(prior.at("new_union_cap")));
    py::require(ranked[0].loss > ranked[1].loss && ranked[0].group == "M=26" && ranked[0].name == "compact prefix");
    struct Dens {
        std::string group, name;
        py::Arb value;
    };
    std::vector<Dens> densities;
    for (const Ranked& r : ranked) {
        py::Arb denominator = 9 * pow(py::Arb::pi(), 2) / 8 - ball_of(r.loss);
        py::require(denominator > 0);
        densities.push_back({r.group, r.name, (pow(py::Arb::pi(), 2) / 2) / denominator});
    }
    py::Arb value = densities[0].value;
    py::require(ball_of(result.at("new_density").at(0)) < value && value < ball_of(result.at("new_density").at(1)));
    py::require(value < ball_of(py::Q::parse("0.628071157312504")));
    js::Value ranked_out = jv::arr();
    for (const Dens& d : densities) {
        js::Value item = jv::arr();
        item.push(jv::s(d.group));
        item.push(jv::s(d.name));
        item.push(jv::s(d.value.str()));
        ranked_out.push(item);
    }
    js::Value out = jv::obj();
    out.set("status", jv::s("PASS"));
    out.set("scope", jv::s("all packings"));
    out.set("dimension", jv::i(4));
    out.set("strict_ceiling", jv::s("0.628071157312504"));
    out.set("ranked_branches", ranked_out);
    out.set("density", jv::s(value.str()));
    out.set("one_branch_headroom", jv::s((value - densities[1].value).str()));
    out.set("M27_cases", jv::i(26));
    std::cout << dumps2(out) << std::flush;
    return 0;
}

}  // namespace d4g
