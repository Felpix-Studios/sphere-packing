// C++ port of verify/replay/check_d6_fresh_global_controls.py: canonical D6 stage mutations plus
// version-correct external v4 controls on a fresh receipt, and the endpoint-transport controls.
//   check_d6_fresh_global_controls PACKAGE RECEIPT --out OUT
// The Python harness adapts test_global_passage.test_stage_structure by an AST edit of one fixture
// count; in C++ the count is an argument of the test function (see D6/global_tests.cpp).
#include <iostream>

#include "../D6/global_tests.hpp"
#include "../common/cli.hpp"

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("run without -O (C++: built with NDEBUG)");
        std::string package, receipt, out;
        std::vector<std::string> positional;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--out" && i + 1 < argc) out = argv[++i];
            else positional.push_back(a);
        }
        if (positional.size() != 2 || out.empty()) throw cli::SystemExit("usage: check_d6_fresh_global_controls PACKAGE RECEIPT --out OUT", 2);
        std::cout << d6tests::fresh_global_controls(positional[0], positional[1], out);
        return 0;
    });
}
