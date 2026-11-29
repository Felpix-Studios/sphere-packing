// Unit test: the pure functions and the census classes of the graph-anchor replay chain. Prints CASE lines; tests/golden/chain_units.txt
// holds the lines that the Python producer code printed for the same cases (those up to 2,000 characters).
//   chain_unit_test [PKG_ROOT]
#include <algorithm>
#include <functional>
#include <iostream>
#include <set>
#include <type_traits>

#include "chain.hpp"
#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "util.hpp"

using namespace d4s;
using namespace d4s::price;
using py::Q;

static void line(const std::string& name, const std::string& text) { std::cout << "CASE " << name << " " << text << std::endl; }
static void attempt(const std::string& name, const std::function<js::Value()>& f) {
    try {
        line(name, js::dump(f()));
    } catch (const d4::SystemExit&) {
        line(name, "ERROR SystemExit");
    } catch (const py::Exception& e) {
        line(name, std::string("ERROR ") + e.type_name() + ": " + std::string(e.what()).substr(0, 160));
    }
}
static js::Value ji(long x) { return js::Value::integer(x); }
static js::Value jopt_counted(const std::optional<Counted>& c) { return c ? jcounted(*c) : js::Value::null(); }
static js::Value jsigs(const std::vector<Signature>& v) {
    js::Value a = js::Value::array();
    for (const Signature& s : v) a.push(jsig(s));
    return a;
}
static js::Value jllist(const std::vector<std::vector<long>>& v) {
    js::Value a = js::Value::array();
    for (const auto& x : v) a.push(jl(x));
    return a;
}
static js::Value jnewlow(const NewLow& r) {
    js::Value a = js::Value::array();
    a.push(js::Value::boolean(r.first));
    a.push(jopt_sig(r.second));
    return a;
}
static js::Value pair2(const js::Value& a, const js::Value& b) {
    js::Value r = js::Value::array();
    r.push(a);
    r.push(b);
    return r;
}
static std::string hist_name(const Histogram& h) { return "(" + std::to_string(h[0]) + ", " + std::to_string(h[1]) + ", " + std::to_string(h[2]) + ", " + std::to_string(h[3]) + ")"; }
static std::vector<long> reps(std::initializer_list<std::pair<long, int>> runs) {
    std::vector<long> out;
    for (const auto& r : runs)
        for (int i = 0; i < r.second; i++) out.push_back(r.first);
    return out;
}
static Q P(int e) { return Q(10).pow(e); }

template <class T>
static void digest_class(const std::string& name, T& census, long stride = 1, long cap = 60) {
    constexpr bool admissible = std::is_base_of<Ties, T>::value;
    constexpr bool costs = std::is_base_of<Hereditary, T>::value;
    std::vector<Census::RowItem> rows = sorted_rows(census, census.incumbent);
    long total_profiles = 0, taken = 0;
    std::string acc;
    for (size_t index = 0; index < rows.size(); index++) {
        if (index % (size_t)stride) continue;
        const long edges = rows[index].edges, wedges = rows[index].wedges;
        const long upper = census.allowed_triangle_max(edges, wedges, census.incumbent);
        long seen = 0;
        eligible_degrees(census, edges, wedges, upper, [&](const std::vector<long>& degrees, const Histogram& histogram) {
            seen++;
            if (seen > cap) return true;
            total_profiles++;
            js::Value item = js::Value::array();
            item.push(ji(edges));
            item.push(ji(wedges));
            item.push(ji(upper));
            item.push(jl(degrees));
            item.push(js::Value::str(js::dump(jnewlow(census.new_low(edges, wedges, upper, histogram)))));
            if constexpr (admissible) item.push(js::Value::str(js::dump(jnewlow(census.admissible_degree(edges, wedges, upper, degrees, histogram)))));
            if constexpr (costs) item.push(js::Value::str(js::dump(rank_costs_json(census.costs(edges, wedges, upper, degrees)))));
            acc += js::dump(item);
            return false;
        });
        taken++;
    }
    std::optional<Witness> wit = census.witness(rows[0].edges, rows[0].wedges, rows[0].triangles);
    js::Value out = js::Value::array();
    out.push(ji((long)rows.size()));
    out.push(ji(taken));
    out.push(ji(total_profiles));
    out.push(js::Value::str(util::sha256_hex(acc)));
    out.push(js::Value::integer_text(census.incumbent.str()));
    out.push(wit ? witness_json(*wit) : js::Value::null());
    line("class." + name, js::dump(out));
}

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc > 1) set_package_root(argv[1]);
        // ---- reverse_signatures
        for (long zeros = 0; zeros < 3; zeros++)
            for (long ones = 0; ones < 3; ones++)
                for (long twos = 0; twos < 8; twos++)
                    for (long threes = 0; threes < 3; threes++)
                        for (long alpha : {3L, 5L})
                            attempt("reverse." + std::to_string(zeros) + "." + std::to_string(ones) + "." + std::to_string(twos) + "." + std::to_string(threes) + "." + std::to_string(alpha), [&] {
                                const auto& r = reverse_signatures(zeros, ones, twos, threes, alpha);
                                if (!r) return js::Value::null();
                                js::Value a = js::Value::array();
                                a.push(jsigs(r->signatures));
                                a.push(ji(r->reps));
                                a.push(ji(r->attached));
                                return a;
                            });
        attempt("reverse.negative", [] { return js::Value::boolean(reverse_signatures(0, -1, 0, 0, 5).has_value()); });
        // ---- three_signatures
        for (long core = 0; core < 7; core++)
            for (long zeros = 0; zeros < 4; zeros++)
                for (long alpha : {4L, 5L})
                    attempt("three." + std::to_string(core) + "." + std::to_string(zeros) + "." + std::to_string(alpha), [&] {
                        const ThreeSpectrum& r = three_signatures(core, zeros, alpha);
                        js::Value masks = js::Value::array();
                        for (const auto& m : r.masks) masks.push(jl({m[0], m[1]}));
                        js::Value a = js::Value::array();
                        a.push(jcounted(r.spectrum));
                        a.push(ji(r.representatives));
                        a.push(masks);
                        return a;
                    });
        // ---- color spectrum
        auto color = [](const Histogram& h, long budget) {
            const Spectrum& r = color_spectrum(h, 5, budget);
            return pair2(jopt_counted(r.signatures), r.info);
        };
        for (long zeros = 0; zeros < 2; zeros++)
            for (long ones = 0; ones < 3; ones++)
                for (long twos = 0; twos < 5; twos++)
                    for (long threes = 0; threes < 7; threes++) {
                        if (ones + twos + threes > 7) continue;
                        attempt("color." + std::to_string(zeros) + "." + std::to_string(ones) + "." + std::to_string(twos) + "." + std::to_string(threes),
                                [&] { return color({zeros, ones, twos, threes}, CANDIDATE_LIMIT); });
                    }
        for (Histogram h : {Histogram{0, 0, 3, 5}, Histogram{0, 1, 2, 5}, Histogram{0, 0, 0, 8}, Histogram{1, 0, 2, 5}}) attempt("color.budget." + hist_name(h), [&] { return color(h, 3000); });
        for (Histogram h : {Histogram{0, 0, 3, 6}, Histogram{0, 2, 4, 5}}) attempt("color.wide." + hist_name(h), [&] { return color(h, CANDIDATE_LIMIT); });
        // ---- spectrum_nine
        auto nine = [](const Histogram& h, long budget) {
            const Spectrum& r = spectrum_nine(h, 5, budget);
            js::Value info = r.info;
            if (info.contains("status") && eq_str(info.at("status"), "BUDGET RETAINED")) info.erase("raw_candidates_lower_bound");
            return pair2(jopt_counted(r.signatures), info);
        };
        for (Histogram h : {Histogram{0, 0, 1, 8}, Histogram{0, 1, 0, 8}, Histogram{0, 0, 2, 7}, Histogram{0, 1, 1, 7}, Histogram{0, 0, 3, 6}, Histogram{0, 0, 9, 0}, Histogram{1, 0, 1, 8},
                            Histogram{0, 2, 2, 5}, Histogram{0, 0, 4, 5}, Histogram{0, 3, 3, 3}, Histogram{0, 0, 3, 4}})
            attempt("nine." + hist_name(h), [&] { return nine(h, CANDIDATE_LIMIT); });
        attempt("nine.budget", [&] { return nine({0, 0, 1, 8}, 50); });
        // ---- ties
        attempt("four_four", [] {
            const FourFour& r = four_four();
            return pair2(r.signatures ? jsigs(*r.signatures) : js::Value::null(), r.info);
        });
        attempt("four_four.budget", [] {
            const FourFour& r = four_four(1000);
            return pair2(r.signatures ? jsigs(*r.signatures) : js::Value::null(), r.info);
        });
        const std::vector<std::vector<long>> highs = {reps({{8, 14}, {6, 1}, {4, 2}}), reps({{8, 13}, {7, 2}, {4, 2}}), reps({{9, 13}, {6, 1}}), reps({{8, 13}, {4, 7}}), reps({{8, 14}}),
                                                      reps({{5, 2}, {4, 1}}), reps({{6, 1}, {5, 1}, {4, 2}})};
        for (const auto& high : highs) {
            long sum = 0;
            for (long d : high) sum += d;
            for (long crosses : {0L, 1L, 2L, 5L, 8L, 12L, 20L, 33L})
                for (long active : {3L, 6L, 9L})
                    attempt("core_degrees." + std::to_string(high.size()) + "." + std::to_string(sum) + "." + std::to_string(crosses) + "." + std::to_string(active), [&] {
                        const CoreDegrees& r = core_degrees(high, crosses, active);
                        return pair2(r.allocations ? jllist(*r.allocations) : js::Value::null(), ji(r.nodes));
                    });
        }
        attempt("core_degrees.unsorted", [] { return ji(core_degrees({4, 8}, 3, 3).nodes); });
        attempt("core_degrees.low", [] { return ji(core_degrees({8, 3}, 3, 3).nodes); });
        Census census0;
        const sign::TriangleTable& table = census0.table;
        const std::vector<std::vector<long>> budget_lists = {reps({{8, 14}}),          reps({{7, 14}}),           reps({{9, 13}, {3, 1}}),   reps({{10, 12}}),
                                                             reps({{11, 6}, {4, 6}}),  reps({{6, 10}}),           reps({{12, 9}}),           reps({{4, 12}}),
                                                             reps({{5, 8}})};
        for (const auto& degrees : budget_lists) {
            long total = 0;
            for (long d : degrees) total += d;
            if (total % 2) continue;
            for (long alpha = 0; alpha <= 5; alpha++)
                for (int extra = 0; extra < 2; extra++) {
                    const long edges = total / 2;
                    for (long triangles : {0L, 10L, 60L, 400L})
                        attempt("core_budget." + std::to_string(degrees.size()) + "." + std::to_string(degrees[0]) + "." + std::to_string(alpha) + "." + std::to_string(triangles), [&] {
                            CoreBudget r = core_budget(table, degrees, edges, alpha, triangles);
                            return pair2(js::Value::boolean(r.passes), r.bounds);
                        });
                }
        }
        attempt("core_budget.badsum", [&] {
            CoreBudget r = core_budget(table, reps({{8, 14}}), 55, 3, 10);
            return pair2(js::Value::boolean(r.passes), r.bounds);
        });
        // ---- tags
        for (Histogram h : {Histogram{0, 0, 6, 3}, Histogram{0, 1, 1, 8}, Histogram{0, 0, 6, 0}, Histogram{0, 1, 1, 7}})
            attempt("tags.spectrum." + hist_name(h), [&] {
                const TagSpectrum& r = checked_spectrum(h, 5);
                return pair2(jopt_counted(r.signatures), r.info);
            });
        attempt("tags.spectrum.alpha", [] { return ji(checked_spectrum({0, 0, 6, 3}, 99).info.size()); });
        // ---- rank pieces
        attempt("minorant.table", [] {
            js::Value all = js::Value::array();
            for (long e : {60L, 69L, 72L})
                for (long w : {300L, 424L, 498L})
                    for (long m : {0L, 5L, 8L, 11L, 12L, 22L}) {
                        auto f = minorant_floor(e, w, m);
                        all.push(jl({e, w, m}));
                        all.arr.back().push(f ? ji(*f) : js::Value::null());
                    }
            return all;
        });
        attempt("minorant.bad", [] { return ji(minorant_floor(60, 300, 23).value_or(-1)); });
        std::vector<long> rank_floors;
        {
            Census c;
            const js::Value& table_json = c.base.at("a23").at("induced_floors_by_size");
            for (long k = 0; k < 23; k++) rank_floors.push_back((long)table_json.at(std::to_string(k)).as_i64());
        }
        attempt("rank_minorant", [&] { return jl(rank_minorant(rank_floors)); });
        attempt("strengthened", [&] {
            Options o = {{2, {1, 5, 3}}, {5, {4, 0, 9}}, {8, {7, 70, 2}}};
            js::Value r = js::Value::object();
            for (const auto& kv : strengthened(o, rank_floors)) r.set(std::to_string(kv.first), jl({kv.second[0], kv.second[1], kv.second[2]}));
            return r;
        });
        attempt("nonneighbor_budget", [] { return ji(nonneighbor_budget(23, 69, 424, 32)); });
        // ---- joint pieces
        attempt("wedge_cap", [] { return ji(wedge_cap(61, 54, 48)); });
        attempt("wedge_cap.bad", [] { return ji(wedge_cap(62, 54, 48)); });
        struct NC {
            long fe, ce, fo, co;
            Q ec, oc, cutoff;
        };
        const std::vector<NC> ncs = {
            {69, 253, 806, 1771, qfloor_q(P(22) / Q(3)), P(20) + Q(7), Q(5) * P(22)},
            {69, 253, 806, 1771, Q(3) * P(20), P(19) + Q(1), P(22)},
            {69, 80, 806, 1771, P(20), P(20), Q(0)},
            {50, 253, 806, 1771, P(21), P(18), P(22)},
            {69, 253, 806, 1771, P(22), P(22), Q(3) * P(23)},
            {69, 253, 900, 1771, Q(7) * P(19), P(20) + Q(3), Q(9) * P(21)},
            {10, 253, 806, 1771, Q(1), Q(1), Q(1)},
            {69, 253, 806, 1771, Q(0), Q(1), Q(1)},
        };
        for (const NC& n : ncs)
            attempt("next_count_price." + std::to_string(n.fe) + "." + std::to_string(n.ce) + "." + std::to_string(n.fo) + "." + n.ec.str() + "." + n.oc.str() + "." + n.cutoff.str(), [&] {
                auto r = next_count_price(n.fe, n.ce, n.fo, n.co, n.ec, n.oc, n.cutoff);
                if (!r) return js::Value::null();
                js::Value a = js::Value::array();
                a.push(js::Value::integer_text(r->score.str()));
                a.push(ji(r->edges));
                a.push(ji(r->ones));
                return a;
            });
        // ---- forced pair, incidence, cohort, pointwise and mixed budgets
        unsigned long state = 987654321UL;
        auto rnd = [&state](unsigned long n) {
            state = state * 6364136223846793005UL + 1442695040888963407UL;
            return (state >> 33) % n;
        };
        std::vector<std::pair<long, std::vector<long>>> lists;
        for (long edges = 62; edges < 80; edges += 2)
            for (int rep = 0; rep < 4; rep++) {
                std::vector<long> degrees(23, 0);
                long remaining = 2 * edges;
                const long top = 10;
                for (int i = 0; i < 23; i++) {
                    const long low = std::max(0L, remaining - top * (22 - i));
                    degrees[(size_t)i] = std::min(remaining, std::max(low, 2 + (long)rnd((unsigned long)(top - 1))));
                    remaining -= degrees[(size_t)i];
                }
                while (remaining > 0) {
                    const size_t index = rnd(23);
                    if (degrees[index] < 22) {
                        degrees[index]++;
                        remaining--;
                    }
                }
                std::sort(degrees.begin(), degrees.end(), std::greater<long>());
                lists.push_back({edges, degrees});
            }
        {
            std::set<AnchorKey> keys;
            for (const auto& kv : FOUR_KEYS) keys.insert(kv.first);
            for (const auto& kv : TAG_ANCHORS) keys.insert(kv.first);
            for (const auto& kv : TIE_ANCHORS) keys.insert(kv.first);
            for (const AnchorKey& k : keys) lists.push_back({std::get<0>(k), std::get<2>(k)});
            lists.push_back({72, reps({{9, 13}, {3, 7}, {2, 3}})});
        }
        for (size_t index = 0; index < lists.size(); index++) {
            const long edges = lists[index].first;
            const std::vector<long>& degrees = lists[index].second;
            const std::string tag = std::to_string(index) + "." + std::to_string(edges) + "." + std::to_string(degrees[0]);
            attempt("forced." + tag, [&] { return forced_graph(edges, 54, degrees).json; });
            attempt("incidence_budget." + tag, [&] { return incidence_budget(edges, rank_floors, degrees).json; });
            attempt("pointwise." + tag, [&] { return pointwise_classes(edges, rank_floors, degrees); });
            attempt("mixed." + tag, [&] { return mixed_budget(edges, rank_floors, degrees); });
        }
        attempt("forced.unsorted", [] { return forced_graph(10, 5, {3, 5, 2}).json; });
        // ---- census classes
        {
            Reverse c1;
            digest_class("Reverse", c1);
        }
        {
            Three c;
            digest_class("Three", c);
        }
        {
            Wide c;
            digest_class("Wide", c);
        }
        {
            Colors c;
            digest_class("Colors", c);
        }
        {
            Nine c;
            digest_class("Nine", c);
        }
        {
            Ties c;
            digest_class("Ties", c);
        }
        {
            Tags c;
            digest_class("Tags", c);
        }
        {
            Four c;
            digest_class("Four", c);
        }
        {
            Hereditary c;
            digest_class("Hereditary", c);
        }
        js::Value parent = checked("rank-6080/review-1");
        js::Value small_parent = small_load_parent();
        {
            Bulk c(parent, std::make_shared<LimitMap>(inherited_limits(small_parent)));
            digest_class("Bulk", c);
        }
        {
            Incidence c(small_parent);
            digest_class("Incidence", c);
        }
        js::Value sealed_inc = sealed_incidence();
        {
            Cohort c(small_parent, sealed_inc);
            digest_class("Cohort", c);
        }
        js::Value sealed_coh = sealed_cohort();
        {
            Pointwise c(small_parent, sealed_inc, sealed_coh);
            digest_class("Pointwise", c);
        }
        js::Value sealed_pt = sealed_pointwise();
        {
            Mixed c(small_parent, sealed_inc, sealed_coh, sealed_pt);
            digest_class("Mixed", c);
        }
        // ---- profile_price
        Hereditary hc;
        const std::vector<long> sole = reps({{9, 13}, {3, 7}, {2, 3}});
        const std::vector<long> tags_anchor = reps({{9, 13}, {6, 1}, {3, 3}, {2, 6}});
        struct PP {
            long e, w, t;
            const std::vector<long>* d;
        };
        for (const PP& p : {PP{72, 492, 26, &sole}, PP{72, 492, 30, &sole}, PP{72, 492, 10, &sole}, PP{72, 498, 31, &tags_anchor}})
            attempt("profile_price." + std::to_string(p.e) + "." + std::to_string(p.w) + "." + std::to_string(p.t), [&] { return profile_price(hc, p.e, p.w, p.t, *p.d).json; });
        return 0;
    });
}
