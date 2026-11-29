// Port of schur/residual-5555/profile-5794/price_profiles.py (exact_price, run); the degree and leaf searches are in price_base.cpp.
#include "price_profiles.hpp"

#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <algorithm>
#include <tuple>

#include "order_stat.hpp"
#include "pyerr.hpp"
#include "rank_joint.hpp"
#include "util.hpp"

namespace d4s::price {

namespace {
const long NEAR = 23, INDEPENDENCE = 5;
const long VERTEX_BUDGET = 2000000;
bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }
long comb(long n, long k) { return comb_long(n, k); }

Q qfloor_q(const Q& x) {
    fmpz_t n;
    fmpz_init(n);
    fmpz_fdiv_q(n, fmpq_numref(x.v), fmpq_denref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
Q qceil_q(const Q& x) {
    fmpz_t n;
    fmpz_init(n);
    fmpz_cdiv_q(n, fmpq_numref(x.v), fmpq_denref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
Q qlcm_den(const Q& a, const Q& b) {
    fmpz_t l;
    fmpz_init(l);
    fmpz_lcm(l, fmpq_denref(a.v), fmpq_denref(b.v));
    Q r = Q::from_fmpz(l);
    fmpz_clear(l);
    return r;
}
Q qnumerator(const Q& x) {
    fmpz_t n;
    fmpz_init_set(n, fmpq_numref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
Q qdenominator(const Q& x) {
    fmpz_t n;
    fmpz_init_set(n, fmpq_denref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
js::Value jl(const std::vector<long>& v) {
    js::Value a = js::Value::array();
    for (long x : v) a.push(js::Value::integer(x));
    return a;
}

js::Value exact_price(const js::Value& frozen, const Q& cap_headroom, bool vertex_budgets, bool leaf_budgets, bool core_budgets, bool path_budgets) {
    const js::Value& old = frozen.at("a23");
    const js::Value& data = old.at("rank_bound");
    Q cosine = fr_of(data.at("cosine_upper")), cut = fr_of(data.at("negative_projection_cut"));
    EdgeBound bound = edge_bound(NEAR, 4, cosine, &cut, true);
    DegreeProfile prof = degree_profile(bound, true);
    js::Value floors_json = js::Value::object();
    for (const auto& kv : prof.floors) floors_json.set(std::to_string(kv.first), js::Value::integer(kv.second));
    require_v(js::equal(bound.json, data) && js::equal(floors_json, old.at("induced_floors_by_size")), "frozen rank geometry changed");
    const js::Value& incidence = old.at("original_incidence");
    const long edge_base = incidence.at("qualified_001_at_least").as_i64() / 2, ones_base = incidence.at("qualified_000_at_least").as_i64();
    require_v(edge_base == 42 && ones_base == 806 && prof.floors.at(22) == 61 && bound.edge_floor == 69, "frozen marked counts changed");
    Q w0 = fr_of(old.at("degree_tally").at("edge_weight")), w1 = fr_of(old.at("degree_tally").at("triple_weight"));
    Q scale = qlcm_den(w0, w1);
    Q per_edge = qnumerator(w0) * (scale / qdenominator(w0)), per_triple = qnumerator(w1) * (scale / qdenominator(w1));
    require_v(per_edge > Q(0) && per_triple > Q(0) && cap_headroom > Q(0), "nonpositive price or reserve");
    Q old_credit = fr_of(old.at("added23"));
    Q limit = qceil_q((old_credit + cap_headroom + Q(1) / Q::parse("1000000000000000000000000")) * scale);
    sign::TriangleTable table(NEAR);
    auto score = [&](long edges, long wedges, long triangles) {
        const long ones = std::max(ones_base, (NEAR - 2) * edges - wedges + triangles);
        return std::make_pair(Q(edges - edge_base) * per_edge + Q(ones - ones_base) * per_triple, ones);
    };
    struct Row {
        Q amount;
        long edges, wedges, triangles, ones;
    };
    std::vector<Row> rows;
    long scans = 0, cutoff = comb(NEAR, 2) + 1;
    for (long edges = bound.edge_floor; edges < cutoff; edges++) {
        if (Q(edges - edge_base) * per_edge >= limit) {
            cutoff = edges;
            break;
        }
        const long cap = prof.by_edges.at(edges).first, wedge_top = prof.by_edges.at(edges).second;
        for (long wedges = sign::balanced(2 * edges, NEAR, 2); wedges <= wedge_top; wedges++) {
            scans++;
            std::optional<long> triangles = table.triangle_floor(edges, wedges, 0, cap);
            if (!triangles) continue;
            auto sc = score(edges, wedges, *triangles);
            if (sc.first < limit && sc.second <= comb(NEAR, 3)) rows.push_back({sc.first, edges, wedges, *triangles, sc.second});
        }
    }
    std::stable_sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
        if (a.amount != b.amount) return a.amount < b.amount;
        return std::make_tuple(a.edges, a.wedges, a.triangles, a.ones) < std::make_tuple(b.edges, b.wedges, b.triangles, b.ones);
    });
    {
        bool ok = !rows.empty() && rows[0].amount / scale == old_credit;
        if (ok) {
            const js::Value& want = old.at("degree_tally").at("minimizing_relaxed_row");
            ok = want.is_array() && want.size() == 4 && js::equal(want, jl({rows[0].edges, rows[0].wedges, rows[0].triangles, rows[0].ones}));
        }
        require_v(ok, "old exact relaxed minimum did not reproduce");
    }
    long nodes = 0, tested = 0, probes = 0, empty = 0, raised = 0;
    Q best = limit;
    js::Value proof;   // null until a row is found
    std::function<void()> visit = [&] {
        nodes++;
        require_v(nodes <= VERTEX_BUDGET, "exact joint degree node budget exhausted");
    };
    std::map<std::array<long, 2>, std::map<long, std::vector<long>>> bounds_cache;
    auto bounds = [&](long edges, long triangles) -> const std::map<long, std::vector<long>>& {
        const std::array<long, 2> k = {edges, triangles};
        auto it = bounds_cache.find(k);
        if (it != bounds_cache.end()) return it->second;
        std::map<long, std::vector<long>> out;
        for (const auto& o : table.options(NEAR, INDEPENDENCE, edges, triangles)) out[o[0]] = {o[1], o[2], sign::balanced(o[0], INDEPENDENCE, 2)};
        return bounds_cache[k] = out;
    };
    std::map<std::array<long, 6>, bool> leaf_cache;   // (edges, triangles, zeros, ones, has_profile, cap*0) -> nonempty
    std::map<std::array<long, 5>, bool> path_cache;
    std::map<long, long> floors_plus = prof.floors;
    floors_plus[NEAR] = bound.edge_floor;
    for (const Row& row : rows) {
        if (row.amount >= best) break;
        tested++;
        const long edges = row.edges, wedges = row.wedges, lower = row.triangles;
        const long cap = prof.by_edges.at(edges).first;
        std::vector<long> prefix = {0};
        for (long count = 1; count <= NEAR; count++) prefix.push_back(edges - prof.floors.at(NEAR - count) + comb(count, 2));
        auto witness_at = [&](long triangles) -> std::optional<std::vector<long>> {
            probes++;
            Limits limits;
            const Limits* lim = nullptr;
            if (vertex_budgets) {
                limits.first = bounds(edges, triangles);
                limits.second = {(NEAR - 3) * triangles, (NEAR - 2) * edges - 2 * wedges + 3 * triangles, 3 * triangles};
                lim = &limits;
            }
            const std::pair<long, long> core_profile = {cap, wedges};
            const std::pair<long, long>* cp = core_budgets ? &core_profile : nullptr;
            LowDegrees low_degrees = [&](long zeros, long ones, long twos) {
                const std::array<long, 6> lk = {edges, triangles, zeros, ones, cp ? wedges : -1, 0};   // the cached function also depends on core_profile = (cap, wedges)
                auto it = leaf_cache.find(lk);
                bool leaf;
                if (it != leaf_cache.end()) leaf = it->second;
                else leaf = leaf_cache[lk] = !leaf_choices(table, NEAR, INDEPENDENCE, edges, triangles, zeros, ones, cp).empty();
                if (!leaf) return false;
                if (!path_budgets) return true;
                const std::array<long, 5> pk = {edges, triangles, zeros, ones, twos};
                auto pit = path_cache.find(pk);
                if (pit != path_cache.end()) return pit->second;
                return path_cache[pk] = feasible(table, floors_plus, NEAR, INDEPENDENCE, edges, triangles, zeros, ones, twos);
            };
            auto witness = degree_witness(prefix, cap, edges, wedges, INDEPENDENCE, visit, lim, leaf_budgets ? &low_degrees : nullptr);
            if (witness) {
                check_witness(*witness, prefix, edges, wedges, cap, lim);
                if (leaf_budgets)
                    require_v(low_degrees((long)std::count(witness->begin(), witness->end(), 0), (long)std::count(witness->begin(), witness->end(), 1),
                                          (long)std::count(witness->begin(), witness->end(), 2)),
                              "low-degree witness mismatch");
            }
            return witness;
        };
        long triangles = lower;
        std::optional<std::vector<long>> witness = witness_at(lower);
        if (!witness && vertex_budgets) {
            Q price_left = best - Q(1) - Q(edges - edge_base) * per_edge;
            long permitted_ones = std::min(comb(NEAR, 3), ones_base + (long)qfloor_q(price_left / per_triple).to_double());
            long high = std::min(wedges / 3, permitted_ones - (NEAR - 2) * edges + wedges);
            if (high > lower) {
                std::optional<std::vector<long>> w2 = witness_at(high);
                if (w2) {
                    witness = w2;
                    long left = lower;
                    while (left + 1 < high) {
                        long middle = (left + high) / 2;
                        auto candidate = witness_at(middle);
                        if (!candidate) left = middle;
                        else {
                            high = middle;
                            witness = candidate;
                        }
                    }
                    triangles = high;
                    raised++;
                }
            }
        }
        if (!witness) {
            empty++;
            continue;
        }
        auto sc = score(edges, wedges, triangles);
        best = sc.first;
        Q reciprocal(0);
        for (long d : *witness) reciprocal += Q(1, d + 1);
        proof = js::Value::object();
        proof.set("row", jl({edges, wedges, triangles, sc.second}));
        proof.set("degrees", jl(*witness));
        proof.set("reciprocal_sum", jq(reciprocal));
    }
    Q credit = best / scale;
    require_v(credit > old_credit, "no exact improvement of the frozen marked price");
    js::Value r = js::Value::object();
    if (leaf_budgets) r.set("leaf_budgets", js::Value::boolean(true));
    if (core_budgets) r.set("core_budgets", js::Value::boolean(true));
    if (path_budgets) r.set("path_budgets", js::Value::boolean(true));
    r.set("vertex_budgets", js::Value::boolean(vertex_budgets));
    r.set("old_credit", jq(old_credit));
    r.set("credit", jq(credit));
    r.set("limit_credit", jq(limit / scale));
    r.set("edge_dominance_from", jint(cutoff));
    r.set("scanned_wedge_slots", jint(scans));
    r.set("below_limit_rows", jint((long long)rows.size()));
    r.set("tested_rows", jint(tested));
    r.set("excluded_rows", jint(empty));
    r.set("raised_rows", jint(raised));
    r.set("degree_probes", jint(probes));
    r.set("search_nodes", jint(nodes));
    r.set("minimizing_profile", proof);
    return r;
}
}  // namespace

js::Value profiles_run(const std::string& output, const std::string& replay, bool vertex_budgets, bool leaf_budgets, bool core_budgets, bool path_budgets,
                       std::string* line) {
    const std::string res = pjoin(paths().schur, "residual-5555");
    js::Value frozen = checked("sign-5746/joint-review-1");
    require_v(eq_str(frozen.at("status"), "PASS") && js::equal(checked("sign-5746/coord-joint-review"), frozen), "missing coordinator-confirmed incumbent 5783");
    js::Value before;
    const bool is_replay = !replay.empty();
    if (is_replay) {
        before = checked("profile-5794/" + replay);
        bool ok = eq_str(before.at("status"), "LOCAL PASS");
        const std::pair<const char*, bool> modes[4] = {{"vertex_budgets", vertex_budgets}, {"leaf_budgets", leaf_budgets}, {"core_budgets", core_budgets}, {"path_budgets", path_budgets}};
        for (const auto& m : modes) {
            const js::Value* v = before.at("tally").get(m.first);
            // `before["tally"].get(key, False) is enabled`
            ok = ok && ((v ? (v->is_bool() && v->b == m.second) : !m.second));
        }
        require_v(ok, "selected replay and scope do not match");
        const std::string inherited = util::join(output, "original-5783");
        util::mkdir_new(inherited);
        rank_joint_run(inherited, true, true, true, true, true, nullptr);
        require_v(util::read_file(util::join(inherited, "result.json")) == util::read_file(pjoin(res, "sign-5746/joint-review-1/result.json")),
                  "unmodified original replay differs from 5783");
    }
    const js::Value& old = frozen.at("global");
    Q cap = fr_of(old.at("assembly").at("L"));
    Q a22 = fr_of(old.at("M26")) > fr_of(old.at("M27_a22")) ? fr_of(old.at("M26")) : fr_of(old.at("M27_a22"));
    require_v(cap == fr_of(old.at("M27_a23")) && fr_of(old.at("M27_a23")) > a22, "the frozen a23 branch is not strictly binding");
    Joint joint;
    Q old22 = fr_of(old.at("credit22")), old23 = fr_of(old.at("credit23"));
    require_v(js::equal(evaluation_json(joint.evaluate(old22, old23)), old), "unchanged full assembly changed");
    js::Value tally = exact_price(frozen, cap - a22, vertex_budgets, leaf_budgets, core_budgets, path_budgets);
    Evaluation nw = joint.evaluate(old22, old23 + fr_of(tally.at("credit")) - fr_of(tally.at("old_credit")));
    require_v(nw.M26 == fr_of(old.at("M26")) && nw.M27_a22 == fr_of(old.at("M27_a22")) && nw.M27_a23 < fr_of(old.at("M27_a23")) && nw.assembly.L >= a22,
              "wrong binding passage");
    py::Arb previous = density(cap), current = density(nw.assembly.L);
    require_v(previous - current > d4::os::arb_from_fr(Q(1, 1000000000000000L)), "1e-15 unrounded gain gate did not pass");
    js::Value report = js::Value::object();
    report.set("source", jint(5783));
    report.set("global", evaluation_json(nw));
    report.set("tally", tally);
    report.set("cap_headroom_before", jq(cap - a22));
    report.set("cap_headroom_after", jq(nw.assembly.L - a22));
    report.set("old_density_interval", dbracket_json(decimal_bracket(previous, 30)));
    report.set("new_density_interval", dbracket_json(decimal_bracket(current, 30)));
    report.set("gain_interval", dbracket_json(decimal_bracket(previous - current, 30)));
    if (is_replay) {
        bool ok = true;
        size_t others = 0;
        for (size_t i = 0; i < before.keys.size(); i++) {
            if (before.keys[i] == "status") continue;
            others++;
            const js::Value* mine = report.get(before.keys[i]);
            ok = ok && mine && js::equal(*mine, before.vals[i]);
        }
        require_v(ok && others == report.keys.size(), "fresh exact degree-profile receipt differs");
    }
    js::Value out = report;
    out.set("status", js::Value::str(is_replay ? "PASS" : "LOCAL PASS"));
    save_result(output, "result.json", out);
    if (line) *line = std::string("D4 INTEGER DEGREES ") + (is_replay ? "REPLAY" : "SELECTION") + ": PASS < " + nw.strict_15dp;
    return report;
}

}  // namespace d4s::price
