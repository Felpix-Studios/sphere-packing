// Replays the five sealed levels of sign-5746/rank_joint.py with the C++ port. rank_joint_run compares its report with the sealed
// receipt (rank-joint-1, rank-envelope-1, rank-degree-1, rank-profile-1, rank-independence-1) and throws when it differs, as the
// Python does; this program also compares the written result.json with the sealed one (status aside).
//   rank_joint_test PKG_ROOT OUT_DIR [level ...]     level in 0..4 (default: all)
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "rank_joint.hpp"
#include "util.hpp"

using namespace d4s;

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
        d4::init_environment(true);
        if (argc < 3) throw py::AssertionError("usage: rank_joint_test PKG_ROOT OUT_DIR [level ...]");
        set_package_root(argv[1]);
        std::vector<int> levels;
        for (int i = 3; i < argc; i++) levels.push_back(std::stoi(argv[i]));
        if (levels.empty()) levels = {0, 1, 2, 3, 4};
        struct Level {
            const char* name;
            bool envelope, degree, profile, independence;
        };
        const Level all[5] = {{"rank-joint-1", false, false, false, false}, {"rank-envelope-1", true, false, false, false}, {"rank-degree-1", true, true, false, false},
                              {"rank-profile-1", true, true, true, false}, {"rank-independence-1", true, true, true, true}};
        for (int level : levels) {
            const Level& l = all[level];
            const std::string out = util::join(argv[2], l.name);
            util::mkdir_new(out);
            std::string line;
            js::Value report = price::rank_joint_run(out, true, l.envelope, l.degree, l.profile, l.independence, &line);
            js::Value written = read_relocated(util::join(out, "result.json"));
            js::Value sealed = checked(std::string("sign-5746/") + l.name);
            bool same = true;
            for (size_t i = 0; i < written.keys.size(); i++) {
                if (written.keys[i] == "status") continue;
                const js::Value* want = sealed.get(written.keys[i]);
                same = same && want && js::equal(written.vals[i], *want);
            }
            std::cout << l.name << ": " << line << (same ? "  (written result equals the sealed receipt)" : "  MISMATCH") << std::endl;
            if (!same) return 1;
        }
        return 0;
    });
}
