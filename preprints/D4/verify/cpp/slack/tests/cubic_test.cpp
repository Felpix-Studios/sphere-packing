// Replays the sealed receipt cubic-5824/stage-1 with the C++ port of price_cubic.run (the Python replay compares the fresh report with
// the sealed one and the replayed 5794 result byte for byte; so does the port).
//   cubic_test PKG_ROOT OUT_DIR
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "price_cubic.hpp"
#include "pyerr.hpp"
#include "util.hpp"

using namespace d4s;

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc != 3) throw py::AssertionError("usage: cubic_test PKG_ROOT OUT_DIR");
        set_package_root(argv[1]);
        util::mkdir_new(argv[2]);
        std::string line;
        price::cubic_run(argv[2], true, &line);
        std::cout << line << std::endl;
        return 0;
    });
}
