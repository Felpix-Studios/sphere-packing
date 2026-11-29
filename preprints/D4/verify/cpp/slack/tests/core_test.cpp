// Unit test: the prefix-22 assembly (Joint and evaluate) on the shipped data. Prints the lines of tests/golden/joint.txt, which the
// Python producer code printed.
//   core_test [PKG_ROOT]
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "slack.hpp"

int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment(true);
        if (argc > 1) d4s::set_package_root(argv[1]);
        using d4s::Q;
        d4s::Joint joint;
        auto dump = [](const js::Value& v) { return js::dump(v); };
        std::cout << "CASE joint.base_level " << dump(js::Value::str(joint.base_level.str())) << "\n";
        std::cout << "CASE joint.retained " << dump(js::Value::str(joint.retained.str())) << "\n";
        std::cout << "CASE joint.uniform " << dump(js::Value::str(joint.uniform.str())) << "\n";
        const d4s::Paths& P = d4s::paths();
        js::Value anchor = d4s::read_bytes_json(d4s::pjoin(P.slack, "graph_anchor_replay/result.json"));
        Q credit22 = d4s::fr_of(anchor.at("global").at("credit22"));
        struct Case {
            const char* name;
            Q c22, c23;
            bool verify;
        };
        std::vector<Case> cases = {{"anchor", credit22, Q(0), true},        {"anchor_noverify", credit22, Q(0), false},
                                   {"zero", Q(0), Q(0), true},              {"small", Q(1, 10000000), Q(0), false},
                                   {"limit22", Q(1, 1000), Q(0), false},    {"c23", credit22, Q(1, 100000), true},
                                   {"c23_noverify", Q(0), Q(1, 1000000), false}};
        for (const Case& c : cases) std::cout << "CASE evaluate." << c.name << " " << dump(d4s::evaluation_json(joint.evaluate(c.c22, c.c23, c.verify))) << "\n";
        return 0;
    });
}
