// Replays one level of the graph-anchor chain with the C++ port: each level replays every level below it and compares the
// child result.json with the sealed receipt byte for byte, as the Python assemble() does.
//   chain_test PKG_ROOT OUT_DIR LEVEL      LEVEL is colors, nine, ties, tags, four, rank, bulk, incidence, cohort, pointwise, mixed or joint
#include <iostream>

#include "chain.hpp"
#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "util.hpp"

using namespace d4s;

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc != 4) throw py::AssertionError("usage: chain_test PKG_ROOT OUT_DIR LEVEL");
        set_package_root(argv[1]);
        util::mkdir_new(argv[2]);
        const std::string level = argv[3];
        std::string line;
        if (level == "colors") line = price::colors_assemble(argv[2], true);
        else if (level == "nine") line = price::nine_assemble(argv[2], true);
        else if (level == "ties") line = price::ties_assemble(argv[2], true);
        else if (level == "tags") line = price::tags_assemble(argv[2], true);
        else if (level == "four") line = price::four_assemble(argv[2], true);
        else if (level == "rank") line = price::rank_assemble(argv[2], true);
        else if (level == "bulk") line = price::thresholds_assemble(argv[2], true);
        else if (level == "incidence") line = price::incidence_assemble(argv[2], true);
        else if (level == "cohort") line = price::cohort_assemble(argv[2], true);
        else if (level == "pointwise") line = price::pointwise_assemble(argv[2], true);
        else if (level == "mixed") line = price::mixed_assemble(argv[2], true);
        else if (level == "joint") line = price::joint_run(argv[2], true, "gate-1");
        else throw py::AssertionError("unknown level " + level);
        std::cout << line << std::endl;
        return 0;
    });
}
