// Step 06: D4/reconstruct.py (with frontier.audit, graph_lemmas.check and the short exclusions).
#include <algorithm>
#include <iostream>
#include <set>
#include <tuple>

#include "arbx.hpp"
#include "census.hpp"
#include "jx.hpp"
#include "paths.hpp"
#include "rules.hpp"
#include "steps.hpp"

namespace d4g {

namespace {

using Key3 = std::tuple<i64, i64, i64>;

struct Version {
    Key3 key;
    const char* name;
    int count;
};
const Version VERSIONS[9] = {
    {{61, 280, 12}, "v33 seed10 W280", 1},
    {{61, 281, 12}, "v33 seed10 W281", 2},
    {{61, 286, 13}, "v35 complete W286", 4},
    {{61, 287, 13}, "v33 complete W287", 3},
    {{61, 291, 14}, "v35 low-degree or v36 four-anchor", 5},
    {{61, 292, 14}, "v33 forced adjacency", 2},
    {{61, 297, 15}, "v35 low-degree", 1},
    {{62, 306, 12}, "v35 complete W306 free part", 3},
    {{62, 307, 12}, "v33 complete W307 free part", 2},
};

py::Q price(i64 e, i64 w, i64 t, const std::vector<py::Q>& weights) {
    py::Q s = weights.at(0) * py::Q((long)(20 * e - w + t - 696));
    s += weights.at(1) * py::Q((long)(e - 38));
    s += weights.at(2) * py::Q((long)w);
    s += weights.at(3) * py::Q((long)t);
    return s;
}

py::Arb ball(const py::Q& value) { return py::Arb::from_fmpq(py::Q::parse(value.str())); }   // arb(fmpq(str(value)))

Degrees degrees_of(const js::Value& row) {
    Degrees d;
    for (const js::Value& x : row.at("degrees").arr) d.push_back(x.as_i64());
    return d;
}

js::Value strict_assembly(const js::Value& census, const js::Value& audit, const js::Value& frontier_rows) {
    const Paths& P = paths();
    py::ctx.prec = 400;
    std::vector<py::Q> weights;
    for (const js::Value& w : census.at("weights").arr) weights.push_back(fraction_of(w));
    py::require(weights.size() == 4, "four weights");
    for (const py::Q& w : weights) py::require(w.sign() > 0, "positive weights");
    py::Q target = py::Q::parse("0.628071145232134");
    py::Q required = price(61, 285, 13, weights);
    py::require(required == fraction_of(audit.at("target_price")) && required < fraction_of(census.at("target")), "required price");
    py::Q old_credit = fraction_of(census.at("new_credit"));
    py::require(old_credit < required, "old credit below required");
    js::Value assembly = read_json(util::join(P.prior, "v32-assembly.json"));
    std::vector<py::Q> prefix;
    for (const js::Value& v : assembly.at("prefix25").arr) prefix.push_back(fraction_of(v));
    auto max_except22 = [&](const std::vector<py::Q>& p) {
        py::Q best;
        bool first = true;
        for (size_t i = 0; i < p.size(); ++i) {
            if (i == 22) continue;
            if (first || p[i] > best) best = p[i];
            first = false;
        }
        return best;
    };
    py::require(prefix.size() == 26 && prefix[22] > max_except22(prefix), "prefix entry 22 is the maximum");
    std::vector<std::pair<std::pair<std::string, std::string>, py::Q>> original;   // dict order
    const js::Value& branches = assembly.at("branches");
    for (size_t i = 0; i < branches.keys.size(); ++i) {
        const js::Value& values = branches.vals[i];
        for (size_t j = 0; j < values.keys.size(); ++j) original.push_back({{branches.keys[i], values.keys[j]}, fraction_of(values.vals[j])});
    }
    auto find_original = [&](const std::pair<std::string, std::string>& key) -> py::Q& {
        for (auto& [k, v] : original)
            if (k == key) return v;
        throw py::KeyError("branch");
    };
    std::pair<std::string, std::string> key = {"M=26", "compact prefix"};
    py::Q max_original = original.at(0).second;
    for (auto& [k, v] : original) max_original = std::max(max_original, v);
    py::require(original.size() == 17 && find_original(key) == max_original, "17 branches, compact prefix is the maximum");
    py::Q tail = find_original(key) - prefix[22];
    py::Arb unit = pow(py::Arb::pi(), 2) / 2;
    auto density = [&](const py::Q& loss) {
        py::Arb denominator = 9 * pow(py::Arb::pi(), 2) / 8 - ball(loss);
        py::require(denominator > 0, "positive denominator");
        return unit / denominator;
    };
    std::vector<py::Q> new_prefix = prefix;
    new_prefix[22] -= required - old_credit;
    py::require(new_prefix[22] > max_except22(new_prefix), "new prefix entry 22 is the maximum");
    std::vector<std::pair<std::pair<std::string, std::string>, py::Q>> ranked = original;
    py::Q max_new = new_prefix.at(0);
    for (const py::Q& v : new_prefix) max_new = std::max(max_new, v);
    for (auto& [k, v] : ranked)
        if (k == key) v = max_new + tail;
    py::Q max_ranked = ranked.at(0).second;
    for (auto& [k, v] : ranked) max_ranked = std::max(max_ranked, v);
    for (auto& [k, v] : ranked)
        if (k == key) py::require(v == max_ranked, "ranked branch is the maximum");
    py::Arb target_ball = ball(target);
    for (auto& [k, loss] : ranked) py::require(density(loss) < target_ball, "density below target");
    for (const js::Value& row : frontier_rows.arr) {
        i64 e = row.at("E").as_i64(), w = row.at("W").as_i64(), t = row.at("T").as_i64();
        py::Q credit = price(e, w, t, weights);
        py::require(credit == fraction_of(row.at("credit")) && credit < required, "row credit");
        py::require(density(find_original(key) - (credit - old_credit)) > target_ball, "row fails the strict density screen");
    }
    std::stable_sort(ranked.begin(), ranked.end(), [](const auto& a, const auto& b) { return a.second > b.second; });
    js::Value balls = jv::arr();
    for (auto& [k, loss] : ranked) {
        js::Value item = jv::obj();
        js::Value branch = jv::arr();
        branch.push(jv::s(k.first));
        branch.push(jv::s(k.second));
        item.set("branch", branch);
        item.set("loss", jv::s(loss.str()));
        item.set("density_ball", jv::s(density(loss).str()));
        balls.push(item);
    }
    js::Value out = jv::obj();
    out.set("conditional_only", jv::b(true));
    out.set("old_credit", jv::s(old_credit.str()));
    out.set("required_credit", jv::s(required.str()));
    out.set("increment", jv::s((required - old_credit).str()));
    out.set("strict_density_target", jv::s(target.str()));
    out.set("density_target_decimal", jv::s("0.628071145232134"));
    out.set("all_cheaper_rows_fail_strict_density_screen", jv::b(true));
    out.set("ranked_density_upper_balls", balls);
    return out;
}

i64 triangle_floor(const HullTable& table, int order, int alpha) { return q_floor(table.lower, order, alpha); }

// short_proof: returns null when there is no exclusion
js::Value short_proof(i64 edges, i64 wedges, i64 triangles, const Degrees& degrees, const HullTable& table,
                      const std::vector<i64>& floors) {
    py::require(degrees.size() == 22 && sum(degrees) == 2 * edges, "degree sum");
    i64 w = 0;
    for (i64 d : degrees) w += comb(d, 2);
    py::require(w == wedges, "wedge sum");
    {
        std::map<i64, i64> counts;
        for (i64 d : degrees) ++counts[d];
        if (std::make_tuple(edges, wedges, triangles) == Key3(61, 291, 14) && counts == std::map<i64, i64>{{4, 7}, {6, 11}, {7, 4}}) {
            i64 outsiders = triangle_floor(table, 17, 4);
            i64 common_outsiders = triangle_floor(table, 13, 3);
            py::require(edges - 2 * 7 < floors.at(20) && edges - 7 == floors.at(21), "floors");
            i64 deletion_floor = table.lower.at({21, 5, (int)(edges - 7)});
            py::require(triangles - outsiders == 3 && common_outsiders > triangles, "outsiders");
            i64 extra = triangles - deletion_floor - 3;
            py::require(extra >= 0 && 16 - floordiv(4 * extra, 2) > count_of(degrees, 6), "extra");
            js::Value out = jv::obj();
            out.set("reason", jv::s("four-anchor attachment capacity"));
            out.set("closed_four_triangle_cap", jv::i(3));
            out.set("anchor_deletion_triangle_floor", jv::i(deletion_floor));
            out.set("per_anchor_extra_cap", jv::i(extra));
            out.set("minimum_distinct_attachments", jv::i(16 - floordiv(4 * extra, 2)));
            out.set("eligible_vertices", jv::i(count_of(degrees, 6)));
            out.set("q13_alpha3_lower", jv::i(common_outsiders));
            return out;
        }
    }
    if (edges != 61 || (triangles != 14 && triangles != 15) || std::find(degrees.begin(), degrees.end(), 3) == degrees.end())
        return jv::null();
    std::set<std::pair<int, int>> forced;
    for (int l = 0; l < 22; ++l)
        for (int r = l + 1; r < 22; ++r)
            if (triangle_floor(table, (int)(20 - degrees[l] - degrees[r]), 3) > triangles || edges - degrees[l] - degrees[r] < floors.at(20))
                forced.insert({l, r});
    for (int vertex = 0; vertex < 22; ++vertex) {
        i64 count = 0;
        for (const auto& e : forced) count += (e.first == vertex || e.second == vertex) ? 1 : 0;
        if (count > degrees[vertex]) {
            js::Value out = jv::obj();
            out.set("reason", jv::s("forced degree overflow"));
            out.set("vertex", jv::i(vertex));
            out.set("degree", jv::i(degrees[vertex]));
            out.set("forced", jv::i(count));
            return out;
        }
    }
    std::vector<std::array<int, 3>> forced_triangles;
    for (int a = 0; a < 22; ++a)
        for (int b = a + 1; b < 22; ++b)
            for (int c = b + 1; c < 22; ++c)
                if (forced.count({a, b}) && forced.count({a, c}) && forced.count({b, c})) forced_triangles.push_back({a, b, c});
    for (int vertex = 0; vertex < 22; ++vertex) {
        std::set<int> closed = {vertex};
        for (const auto& e : forced)
            if (e.first == vertex || e.second == vertex) {
                closed.insert(e.first);
                closed.insert(e.second);
            }
        i64 hit = 0;
        for (const auto& tri : forced_triangles) hit += (closed.count(tri[0]) || closed.count(tri[1]) || closed.count(tri[2])) ? 1 : 0;
        i64 cap = triangles - triangle_floor(table, (int)(21 - degrees[vertex]), 4);
        if (hit > cap) {
            js::Value out = jv::obj();
            out.set("reason", jv::s("forced closed-neighborhood triangle overflow"));
            out.set("vertex", jv::i(vertex));
            out.set("degree", jv::i(degrees[vertex]));
            out.set("forced_triangle_hits", jv::i(hit));
            out.set("hit_cap", jv::i(cap));
            return out;
        }
    }
    return jv::null();
}

// graph_lemmas.check()
js::Value graph_lemmas_check() {
    const Paths& P = paths();
    js::Value census = read_json_strict(util::join(P.fresh, "result.json"));
    js::Value seed = read_json_strict(util::join(P.fresh, "ninth_seed_rule.json"));
    js::Value rule = read_json_strict(util::join(P.fresh, "t13_W288_easy_rule.json"));
    py::require(seed.at("status").as_str() == "EXACT_NINTH_TRIANGLE_SEED_PASS" && seed.at("new_seed").at("13,3").as_i64() == 15, "ninth seed");
    py::require(rule.at("status").as_str() == "EXACT_T13_W288_TWO_PROFILES_EXCLUSION_PASS" &&
                    rule.at("triangle_floor_inputs").at("17,4").as_i64() == 11, "easy rule");
    py::Q target = fraction_of(read_json_strict(util::join(P.prior, "recovery.json")).at("d4").at("price"));
    const js::Value& cw = census.at("weights");
    py::require(cw.size() == 4, "four weights");
    py::Q mark = fraction_of(cw.at(0)), mixed = fraction_of(cw.at(1)), wedge = fraction_of(cw.at(2)), triangle = fraction_of(cw.at(3));
    py::require(py::Q(948 - 696) * mark + py::Q(61 - 38) * mixed + py::Q(285) * wedge + py::Q(13) * triangle == target, "tied price");
    Degrees degrees;
    degrees.insert(degrees.end(), 17, 6);
    degrees.insert(degrees.end(), 5, 4);
    i64 wsum = 0;
    for (i64 d : degrees) wsum += d * (d - 1) / 2;
    py::require(sum(degrees) == 122 && wsum == 285, "tied profile");
    py::require(5 * (1 + 4) > 22);
    js::Value witness = read_json_strict(util::join(P.cont, "q15_eight_triangle_witness.json"));
    py::require(witness.at("vertices").is_int() && witness.at("vertices").as_i64() == 15, "15 vertices");
    std::set<std::pair<i64, i64>> edges;
    const js::Value& we = witness.at("edges");
    for (const js::Value& e : we.arr) {
        if (!e.is_array() || e.size() != 2) throw py::ValueError("edge is not a pair");
        if (!(e.at(0).is_int() && e.at(1).is_int())) throw py::AssertionError("edge endpoints are not integers");
        edges.insert({e.at(0).as_i64(), e.at(1).as_i64()});
    }
    bool ok = edges.size() == we.arr.size();
    for (const auto& [a, b] : edges) ok = ok && 0 <= a && a < b && b < 15;
    py::require(ok, "edge list");
    unsigned long long adj[15] = {0};
    for (const auto& [a, b] : edges) {
        adj[a] |= 1ull << b;
        adj[b] |= 1ull << a;
    }
    std::vector<std::array<i64, 3>> triangles;
    auto has = [&](int a, int b) { return edges.count({a, b}) > 0; };
    for (int a = 0; a < 15; ++a)
        for (int b = a + 1; b < 15; ++b)
            for (int c = b + 1; c < 15; ++c)
                if (has(a, b) && has(a, c) && has(b, c)) triangles.push_back({a, b, c});
    std::vector<unsigned> masks;
    for (const auto& [a, b] : edges) masks.push_back((1u << a) | (1u << b));
    int alpha = 0;
    for (unsigned mask = 0; mask < (1u << 15); ++mask) {
        bool independent = true;
        for (unsigned m : masks)
            if ((mask & m) == m) { independent = false; break; }
        if (independent) alpha = std::max(alpha, bit_count(mask));
    }
    const js::Value& wt = witness.at("triangles");
    bool same = triangles.size() == wt.arr.size();
    for (size_t i = 0; same && i < triangles.size(); ++i) {
        const js::Value& t = wt.at((long)i);
        same = t.is_array() && t.size() == 3;
        for (int k = 0; same && k < 3; ++k) same = t.at(k).is_int() && t.at(k).as_i64() == triangles[i][k];
    }
    py::require(triangles.size() == 8 && alpha == 4 && same, "witness triangles");
    js::Value out = jv::obj();
    out.set("status", jv::s("EXACT_GRAPH_INPUTS_AND_UPPER_WITNESS_PASS"));
    out.set("q17_alpha4_lower", jv::i(11));
    out.set("q13_alpha3_lower_used", jv::i(15));
    out.set("excluded_tied_profile", jv::s("6^17 4^5, T<=13; see written proof in REVIEW.md"));
    out.set("q15_alpha4_upper", jv::i(8));
    out.set("witness_triangles_tested", jv::i(455));
    out.set("witness_subsets_tested", jv::i(32768));
    out.set("packing_bound_improved", jv::b(false));
    return out;
}

}  // namespace

int step06(const std::vector<std::string>&) {
    const Paths& P = paths();
    js::Value old = read_json(util::join(P.prior, "frontier.json"));
    js::Value fresh = frontier_audit();
    py::require(js::equal(fresh, old) && fresh.at("at_target").as_i64() == 5, "frontier audit differs from frontier.json");
    js::Value census = read_json(util::join(P.fresh, "result.json"));
    js::Value rows = fresh.at("cheaper_rows");   // mutated below, as in Python
    std::vector<Key3> keys3;
    std::set<std::tuple<i64, i64, i64, Degrees>> keys;
    for (const js::Value& row : rows.arr) {
        keys3.push_back({row.at("E").as_i64(), row.at("W").as_i64(), row.at("T").as_i64()});
        keys.insert({row.at("E").as_i64(), row.at("W").as_i64(), row.at("T").as_i64(), degrees_of(row)});
    }
    py::require(rows.arr.size() == keys.size() && keys.size() == 23, "23 distinct profiles");
    {
        std::map<Key3, i64> counted;
        for (const Key3& k : keys3) ++counted[k];
        std::map<Key3, i64> expected;
        for (const Version& v : VERSIONS) expected[v.key] = v.count;
        py::require(counted == expected, "profile counts per context");
    }
    js::Value assembly = strict_assembly(census, fresh, rows);
    HullTable table = make_table("v9");
    std::vector<i64> floors = hereditary();
    py::require(floors.at(20) == 48 && floors.at(21) == 54 && floors.at(22) == 61, "hereditary floors");
    {
        std::vector<i64> got = {triangle_floor(table, 13, 3), triangle_floor(table, 14, 3), triangle_floor(table, 17, 4), triangle_floor(table, 18, 4)};
        py::require(got == std::vector<i64>({15, 20, 11, 14}), "triangle floors");
    }
    std::vector<js::Value> exclusions;
    for (size_t i = 0; i < rows.arr.size(); ++i) {
        js::Value& row = rows.arr[i];
        Key3 k3 = keys3[i];
        const char* route = nullptr;
        for (const Version& v : VERSIONS)
            if (v.key == k3) route = v.name;
        if (!route) throw py::KeyError("historical route");
        Degrees d = degrees_of(row);
        row.set("historical_route", jv::s(route));
        js::Value ex = short_proof(std::get<0>(k3), std::get<1>(k3), std::get<2>(k3), d, table, floors);
        row.set("exclusion", ex);
    }
    i64 closed = 0;
    std::map<Key3, i64> by_context;
    for (const js::Value& row : rows.arr)
        if (!row.at("exclusion").is_null()) {
            ++closed;
            ++by_context[{row.at("E").as_i64(), row.at("W").as_i64(), row.at("T").as_i64()}];
        }
    py::require(closed == 8, "eight short exclusions");
    py::require(by_context == std::map<Key3, i64>({{Key3(61, 291, 14), 5}, {Key3(61, 292, 14), 2}, {Key3(61, 297, 15), 1}}), "exclusion contexts");
    const js::Value* control = nullptr;
    for (const js::Value& row : rows.arr) {
        Degrees d = degrees_of(row);
        if (row.at("W").as_i64() == 291 && count_of(d, 7) == 4 && std::find(d.begin(), d.end(), 3) == d.end()) {
            control = &row;
            break;
        }
    }
    if (!control) throw py::RuntimeError("StopIteration");
    py::require(short_proof(control->at("E").as_i64(), control->at("W").as_i64(), 15, degrees_of(*control), table, floors).is_null(), "control");
    for (const js::Value& row : rows.arr)
        if (row.at("T").as_i64() < 14)
            py::require(short_proof(row.at("E").as_i64(), row.at("W").as_i64(), row.at("T").as_i64(), degrees_of(row), table, floors).is_null(),
                        "no short exclusion below T = 14");
    js::Value lemmas = graph_lemmas_check();
    py::require(js::equal(lemmas, read_json(util::join(P.prior, "graph-lemmas.json"))), "graph lemmas");   // reconstruct.read is a plain json.loads

    js::Value out = jv::obj();
    out.set("status", jv::s("RECONSTRUCTED_PRICE_AND_EIGHT_SCOPED_EXCLUSIONS_PASS"));
    js::Value scope = jv::obj();
    scope.set("n", jv::i(22));
    scope.set("alpha_upper", jv::i(5));
    scope.set("F20", jv::i(48));
    scope.set("F21", jv::i(54));
    out.set("graph_scope", scope);
    js::Value window = jv::obj();
    window.set("contexts", census.at("contexts"));
    window.set("survivors", jv::i(76));
    out.set("inherited_v32_window", window);
    out.set("cheaper_profiles", rows);
    out.set("short_exclusions", jv::i(8));
    out.set("cheaper_not_closed_here", jv::i(15));
    out.set("tie_count", fresh.at("at_target"));
    out.set("previous_tie_lemma_not_counted", lemmas.at("excluded_tied_profile"));
    out.set("conditional_all_packings_assembly", assembly);
    std::cout << dumps2(out) << std::flush;
    return 0;
}

}  // namespace d4g
