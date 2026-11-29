// d4graph: the graph steps (06 to 26) of the D4 package check, one process per step.
//   d4graph stepNN [arguments]
// Exit code 0 when the step passes; a failed assertion prints the exception and exits 1.
#ifdef NDEBUG
#error "the proof checks must not be compiled with NDEBUG (the analog of refusing python -O)"
#endif
#include <iostream>
#include <map>
#include <string>
#include <vector>

#include "pyerr.hpp"
#include "steps.hpp"

namespace {
using Fn = int (*)(const std::vector<std::string>&);
const std::map<std::string, Fn> STEPS = {
    {"step06", d4g::step06}, {"step07", d4g::step07}, {"step08", d4g::step08}, {"step09", d4g::step09},
    {"step10", d4g::step10}, {"step11", d4g::step11}, {"step12", d4g::step12}, {"step13", d4g::step13},
    {"step14", d4g::step14}, {"step15", d4g::step15}, {"step16", d4g::step16}, {"step17", d4g::step17}, {"step18", d4g::step18}, {"step19", d4g::step19}, {"step20", d4g::step20}, {"step21", d4g::step21}, {"step22", d4g::step22}, {"step23", d4g::step23},
    {"step24", d4g::step24}, {"step25", d4g::step25}, {"s25_dump", d4g::s25_dump}, {"w287_cnf", d4g::w287_cnf}, {"streamed_check", d4g::streamed_check},
    {"rules_check", d4g::rules_check}, {"census_kinds", d4g::census_kinds}, {"census_dump", d4g::census_dump}, {"bank_validate", d4g::bank_validate}, {"seed_cnf", d4g::seed_cnf}, {"seqcounter", d4g::seqcounter_check}, {"census_single", d4g::census_single}, {"set_order", d4g::set_order},
};
}  // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: d4graph stepNN [arguments]\n";
        return 2;
    }
    auto it = STEPS.find(argv[1]);
    if (it == STEPS.end()) {
        std::cerr << "unknown step " << argv[1] << "\n";
        return 2;
    }
    std::vector<std::string> args(argv + 2, argv + argc);
    try {
        return it->second(args);
    } catch (const py::Exception& e) {
        std::cout << std::flush;
        std::cerr << "Traceback (most recent call last):\n" << e.type_name() << ": " << e.what() << "\n";
        return 1;
    } catch (const std::exception& e) {
        std::cout << std::flush;
        std::cerr << "Traceback (most recent call last):\nstd::exception: " << e.what() << "\n";
        return 1;
    }
}
