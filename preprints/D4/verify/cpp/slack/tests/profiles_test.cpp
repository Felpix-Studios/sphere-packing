// Replays the sealed level paths-1 (and, where a sealed receipt exists, the four lower levels) of profile-5794/price_profiles.py with the C++ port (moments-2, vertex-1, leaves-1, core-1, paths-1).
// profiles_run requires its report to equal the sealed receipt and the replayed 5783 result to be byte-identical with the sealed one,
// as the Python does.
//   profiles_test PKG_ROOT OUT_DIR [level ...]     level in 0..4 (default: 4, the only sealed receipt in the package)
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "price_profiles.hpp"
#include "pyerr.hpp"
#include "util.hpp"

using namespace d4s;

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc < 3) throw py::AssertionError("usage: profiles_test PKG_ROOT OUT_DIR [level ...]");
        set_package_root(argv[1]);
        std::vector<int> levels;
        for (int i = 3; i < argc; i++) levels.push_back(std::stoi(argv[i]));
        if (levels.empty()) levels = {4};   // only the sealed receipt paths-1 is shipped; the lower levels are listed for completeness
        struct Level {
            const char* name;
            bool vertex, leaf, core, path;
        };
        const Level all[5] = {{"moments-2", false, false, false, false}, {"vertex-1", true, false, false, false}, {"leaves-1", true, true, false, false},
                              {"core-1", true, true, true, false},      {"paths-1", true, true, true, true}};
        for (int level : levels) {
            const Level& l = all[level];
            const std::string out = util::join(argv[2], l.name);
            util::mkdir_new(out);
            std::string line;
            price::profiles_run(out, l.name, l.vertex, l.leaf, l.core, l.path, &line);
            std::cout << l.name << ": " << line << std::endl;
        }
        return 0;
    });
}
