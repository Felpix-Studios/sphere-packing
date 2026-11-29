// Unit test: the exact tally of the triangle table and the cover certificate. The output is compared with tests/golden/sign.txt, the
// lines that the Python producer code (sign_graph.py, near_turan.py) printed for the same cases.
//   sign_test        prints the same CASE lines as the Python oracle
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "sign_graph.hpp"
#include "slack.hpp"
#include "util.hpp"

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc > 1) d4s::set_package_root(argv[1]);
        using namespace d4s::sign;
        using py::Q;
        auto line = [](const char* name, const js::Value& v) { std::cout << "CASE " << name << " " << js::dump(v) << "\n"; };
        auto attempt = [&](const char* name, const std::function<js::Value()>& f) {
            try {
                line(name, f());
            } catch (const py::Exception& e) {
                std::cout << "CASE " << name << " ERROR " << e.type_name() << ": " << e.what() << "\n";
            }
        };
        line("target_obstruction", target_obstruction());
        js::Value cover = cover_certificate();
        line("cover_certificate", cover);
        auto wit = clique_witness();
        js::Value w = js::Value::object();
        js::Value parts = js::Value::array();
        for (long p : wit.first) parts.push(js::Value::integer(p));
        w.set("parts", parts);
        js::Value row = js::Value::array();
        for (long r : wit.second) row.push(js::Value::integer(r));
        w.set("row", row);
        line("clique_witness", w);
        TriangleTable table;
        js::Value lower = js::Value::object();
        for (long edges = 38; edges < 60; edges++) lower.set(std::to_string(edges), js::Value::integer(table.lower(22, 5, edges)));
        line("table.lower", lower);
        {   // the whole table in one canonical order (sorted keys)
            js::Value d = table.dump();
            js::DumpOptions o;
            o.sort_keys = true;
            std::cout << "CASE table.full " << js::dump(d, o) << "\n";
        }
        {
            auto opt = [](std::optional<long> v) { return v ? js::Value::integer(*v) : js::Value::null(); };
            js::Value mw = js::Value::array();
            for (long e : {40L, 45L, 50L, 60L, 80L, 100L, 150L, 200L})
                for (long t = 20; t < 400; t += 17) {
                    js::Value r = js::Value::array();
                    for (long x : {e, t, table.max_wedges(e, t), table.max_wedges(e, t, 5), table.max_wedges(e, t, 21)}) r.push(js::Value::integer(x));
                    mw.push(r);
                }
            line("max_wedges", mw);
            js::Value tfs = js::Value::array();
            for (long e : {40L, 45L, 50L, 60L, 80L, 100L, 150L})
                for (long wd = 100; wd < 1200; wd += 83) {
                    js::Value r = js::Value::array();
                    r.push(js::Value::integer(e));
                    r.push(js::Value::integer(wd));
                    r.push(opt(table.triangle_floor(e, wd, 4)));
                    r.push(opt(table.triangle_floor(e, wd, 10, 5)));
                    tfs.push(r);
                }
            line("triangle_floor", tfs);
        }
        const d4s::Paths& P = d4s::paths();
        js::Value census = d4s::read_bytes_json(d4s::pjoin(P.prior, "d4/fresh/result.json"));
        std::vector<Q> weights;
        for (const js::Value& x : census.at("weights").arr) weights.push_back(d4s::fr_of(x));
        Q mark = weights[0], mixed = weights[1] / Q(3), two = weights[2], three = weights[3] + Q(3) * weights[2];
        attempt("tally.cover", [&] { return exact_tally(mark, mixed, two, three, table, &cover).json; });
        attempt("tally.plain", [&] { return exact_tally(mark, mixed, two, three, table, nullptr).json; });
        std::map<long, std::pair<long, long>> profile;
        for (long e = 40; e < 232; e++) profile[e] = {21, 20 * e};
        attempt("tally.floor40", [&] { return exact_tally(mark, mixed, two, three, table, nullptr, 40, &profile).json; });
        attempt("tally.arbitrary", [&] { return exact_tally(Q(1, 8000000), Q(3, 100000000), Q(1, 25000000), Q(1, 9000000), table, &cover).json; });
        attempt("tally.badweights", [&] { return exact_tally(Q(0), mixed, two, three, table, nullptr).json; });
        attempt("tally.nonintegral", [&] { return exact_tally(mark, mixed, two, Q(1, 3) * two, table, nullptr).json; });
        attempt("target.wrong", [&] { return target_obstruction({43, 127, 6, 740}); });
        return 0;
    });
}
