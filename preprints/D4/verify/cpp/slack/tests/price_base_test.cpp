// Unit test (golden file tests/golden/price_base.txt, made by the Python producer code): low_paths, rank_incidence.edge_bound, rank_joint.degree_profile, price_profiles.degree_witness
// and leaf_choices. Prints the same CASE lines as the Python oracle.
//   price_base_test [PKG_ROOT]
#include <iostream>
#include <set>

#include "d4common.hpp"
#include "d4main.hpp"
#include "price_base.hpp"
#include "price_cubic.hpp"
#include "pyerr.hpp"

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
static js::Value jl(const std::vector<long>& v) {
    js::Value a = js::Value::array();
    for (long x : v) a.push(js::Value::integer(x));
    return a;
}
static js::Value jopt(const std::optional<std::vector<long>>& v) { return v ? jl(*v) : js::Value::null(); }

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc > 1) set_package_root(argv[1]);
        for (long size = 0; size <= 6; size++)
            attempt("orbits." + std::to_string(size), [&] {
                OrbitInfo o = orbit_counts(size);
                return jl({o.representatives, o.legal, o.invalid});
            });
        attempt("orbits.7", [&]() -> js::Value { return jl({(long)orbit_counts(7).representatives}); });
        for (long zeros = 0; zeros < 3; zeros++)
            for (long ones = 0; ones < 3; ones++)
                for (long twos = 0; twos < 3; twos++)
                    for (long threes = 0; threes < 7; threes++)
                        for (long alpha : {2L, 4L, 5L})
                            attempt("cubic." + std::to_string(zeros) + "." + std::to_string(ones) + "." + std::to_string(twos) + "." + std::to_string(threes) + "." + std::to_string(alpha), [&] {
                                auto r = cubic_signatures(zeros, ones, twos, threes, alpha);
                                if (!r) return js::Value::null();
                                js::Value pair = js::Value::array();
                                js::Value items = js::Value::array();
                                for (const Signature& s : r->items) {
                                    js::Value t = js::Value::array();
                                    t.push(js::Value::integer(std::get<0>(s)));
                                    t.push(js::Value::integer(std::get<1>(s)));
                                    t.push(jl(std::get<2>(s)));
                                    items.push(t);
                                }
                                pair.push(items);
                                pair.push(js::Value::integer(r->covered));
                                return pair;
                            });
        for (long zero = 0; zero < 4; zero++)
            for (long one = 0; one < 5; one++)
                for (long two = 0; two < 6; two++)
                    for (long alpha : {2L, 3L, 5L})
                        attempt("sig." + std::to_string(zero) + "." + std::to_string(one) + "." + std::to_string(two) + "." + std::to_string(alpha), [&] {
                            js::Value a = js::Value::array();
                            for (const Signature& s : signatures(zero, one, two, alpha)) {
                                js::Value t = js::Value::array();
                                t.push(js::Value::integer(std::get<0>(s)));
                                t.push(js::Value::integer(std::get<1>(s)));
                                t.push(jl(std::get<2>(s)));
                                a.push(t);
                            }
                            return a;
                        });
        struct PC {
            std::string name;
            std::vector<long> stubs;
            bool cycle;
        };
        for (const PC& p : std::vector<PC>{{"(1, 0, 1).False", {1, 0, 1}, false}, {"(0, 0, 0).True", {0, 0, 0}, true}, {"(1, 0, 0, 0, 1).False", {1, 0, 0, 0, 1}, false},
                                           {"(0, 0, 0, 0).True", {0, 0, 0, 0}, true}, {"(1,).False", {1}, false}, {"(0, 1).False", {0, 1}, false}})
            attempt("path_costs." + p.name, [&] { return jl(path_costs(p.stubs, p.cycle)); });
        struct EB {
            long population, dimension;
            Q upper;
            bool has_cut;
            Q cut;
            bool env;
        };
        std::vector<EB> ebs = {{22, 4, Q(206465921, 406465921), true, Q(737, 1000), true}, {22, 4, Q(206465921, 406465921), true, Q(869, 1000), false},
                               {22, 4, Q(206465921, 406465921), false, Q(0), false},       {23, 4, Q(206465921, 406465921), true, Q(737, 1000), true},
                               {9, 4, Q(1, 2), true, Q(737, 1000), true},                 {8, 4, Q(1, 2), false, Q(0), false},
                               {22, 4, Q(1, 2), true, Q(1, 2), false},                    {22, 4, Q(1), true, Q(737, 1000), true},
                               {22, 4, Q(1, 5), true, Q(1, 3), true},                     {30, 3, Q(1, 3), true, Q(9, 10), false}};
        for (const EB& e : ebs)
            attempt("edge_bound." + std::to_string(e.population) + "." + std::to_string(e.dimension) + "." + e.upper.str() + "." + (e.has_cut ? e.cut.str() : "None") + "." +
                        (e.env ? "True" : "False"),
                    [&] { return edge_bound(e.population, e.dimension, e.upper, e.has_cut ? &e.cut : nullptr, e.env).json; });
        SignContext context = parent_context();
        Prepared& prepared = *context.prepared;
        EdgeBound bound = checked_bound(prepared, true, true);
        line("checked_bound", js::dump(bound.json));
        attempt("checked_bound.match", [&] { return checked_bound(prepared, true, false).json; });
        attempt("checked_bound.plain", [&] { return checked_bound(prepared, false, false).json; });
        DegreeProfile dp = degree_profile(bound, true);
        auto floors_json = [](const std::map<long, long>& f) {
            js::Value o = js::Value::object();
            for (const auto& kv : f) o.set(std::to_string(kv.first), js::Value::integer(kv.second));
            return o;
        };
        auto profile_json = [](const DegreeProfile& p) {
            js::Value o = js::Value::object();
            for (const auto& kv : p.by_edges) o.set(std::to_string(kv.first), jl({kv.second.first, kv.second.second}));
            return o;
        };
        line("profile.floors", js::dump(floors_json(dp.floors)));
        line("profile.by_edges", js::dump(profile_json(dp)));
        line("profile0.by_edges", js::dump(profile_json(degree_profile(bound, false))));
        struct IW {
            long size, edges, cap;
        };
        for (const IW& w : std::vector<IW>{{22, 61, 7}, {22, 70, 9}, {23, 80, 10}, {9, 20, 4}, {22, 100, 15}})
            attempt("indep_wedges." + std::to_string(w.size) + "." + std::to_string(w.edges) + "." + std::to_string(w.cap), [&] { return js::Value::integer(independence_wedges(w.size, w.edges, w.cap)); });
        attempt("indep_wedges.bad", [&] { return js::Value::integer(independence_wedges(10, 20, 10)); });

        const long NEAR = 23;
        // the 23-near geometry of price_profiles.exact_price
        Q cut23 = bound.negative_projection_cut;
        EdgeBound bound23 = edge_bound(NEAR, 4, bound.cosine_upper, &cut23, true);
        line("bound23", js::dump(bound23.json));
        dp = degree_profile(bound23, true);
        bound = bound23;
        line("profile23.floors", js::dump(floors_json(dp.floors)));
        line("profile23.by_edges", js::dump(profile_json(dp)));
        sign::TriangleTable table(NEAR);
        std::map<long, long> fl = dp.floors;
        fl[NEAR] = bound.edge_floor;
        for (long edges : {69L, 72L, 76L, 80L, 90L})
            for (long triangles : {0L, 3L, 6L, 10L})
                for (long zeros = 0; zeros < 3; zeros++)
                    for (long ones = 0; ones < 4; ones++)
                        for (long twos = 0; twos < 4; twos++)
                            attempt("feasible." + std::to_string(edges) + "." + std::to_string(triangles) + "." + std::to_string(zeros) + "." + std::to_string(ones) + "." + std::to_string(twos),
                                    [&] { return js::Value::boolean(feasible(table, fl, NEAR, 5, edges, triangles, zeros, ones, twos)); });
        for (long edges : {69L, 75L, 85L})
            for (long triangles : {0L, 2L, 5L, 9L})
                for (long zeros = 0; zeros < 3; zeros++)
                    for (long leaves = 0; leaves < 7; leaves++)
                        for (int with_profile = 0; with_profile < 2; with_profile++) {
                            std::pair<long, long> prof = dp.by_edges.at(edges);
                            std::string pname = with_profile ? "(" + std::to_string(prof.first) + ", " + std::to_string(prof.second) + ")" : "None";
                            attempt("leaf." + std::to_string(edges) + "." + std::to_string(triangles) + "." + std::to_string(zeros) + "." + std::to_string(leaves) + "." + pname,
                                    [&] { return jl(leaf_choices(table, NEAR, 5, edges, triangles, zeros, leaves, with_profile ? &prof : nullptr)); });
                        }
        for (long edges : {69L, 71L, 74L, 78L, 84L, 95L}) {
            const long cap = dp.by_edges.at(edges).first, wtop = dp.by_edges.at(edges).second;
            std::vector<long> prefix = {0};
            for (long count = 1; count <= NEAR; count++) prefix.push_back(edges - dp.floors.at(NEAR - count) + comb_long(count, 2));
            const long lo = sign::balanced(2 * edges, NEAR, 2);
            std::set<long> wedge_set = {lo, lo + 1, (lo + wtop) / 2, wtop - 1, wtop};
            for (long wedges : wedge_set) {
                if (wedges > wtop) continue;
                for (long triangles : {0L, 3L, 8L}) {
                    Limits limits;
                    for (const auto& o : table.options(NEAR, 5, edges, triangles)) limits.first[o[0]] = {o[1], o[2], sign::balanced(o[0], 5, 2)};
                    limits.second = {(NEAR - 3) * triangles, (NEAR - 2) * edges - 2 * wedges + 3 * triangles, 3 * triangles};
                    std::pair<long, long> core_profile = {cap, wedges};
                    LowDegrees leaf_only = [&](long zeros, long ones, long twos) {
                        (void)twos;
                        return !leaf_choices(table, NEAR, 5, edges, triangles, zeros, ones, &core_profile).empty();
                    };
                    LowDegrees path = [&](long zeros, long ones, long twos) {
                        return !leaf_choices(table, NEAR, 5, edges, triangles, zeros, ones, &core_profile).empty() && feasible(table, fl, NEAR, 5, edges, triangles, zeros, ones, twos);
                    };
                    struct Scope {
                        const char* name;
                        const Limits* lim;
                        const LowDegrees* low;
                    };
                    for (const Scope& sc : std::vector<Scope>{{"plain", nullptr, nullptr}, {"vertex", &limits, nullptr}, {"leaf", &limits, &leaf_only}, {"path", &limits, &path}})
                        attempt(std::string("witness.") + sc.name + "." + std::to_string(edges) + "." + std::to_string(wedges) + "." + std::to_string(triangles), [&] {
                            long nodes = 0;
                            auto w = degree_witness(prefix, cap, edges, wedges, 5, [&] { nodes++; }, sc.lim, sc.low);
                            if (w) check_witness(*w, prefix, edges, wedges, cap, sc.lim);
                            js::Value o = js::Value::object();
                            o.set("witness", jopt(w));
                            o.set("nodes", js::Value::integer(nodes));
                            return o;
                        });
                }
            }
        }
        return 0;
    });
}
