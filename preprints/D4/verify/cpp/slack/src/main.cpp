// check_d4_slack: step 26 of verify/run_all.py (slack floors of prefix entry 22).
//   check_d4_slack [--base OUT/base]        the checker
//   check_d4_slack --stage NAME --out DIR   one stage process (started by the checker itself)
#include <iostream>

#include "d4common.hpp"
#include "d4main.hpp"
#include "pyerr.hpp"
#include "slack.hpp"
#include "stages.hpp"
#include "stage_model.hpp"
#include "util.hpp"

int main(int argc, char** argv) {
    return d4::guarded_main([&]() -> int {
#ifdef NDEBUG
        // the Python refuses `python -O`; every check here is an explicit test, but the guard stays
        throw py::RuntimeError("build without NDEBUG: this checker refuses an optimized-assert build");
#endif
        d4::init_environment(true);
        std::vector<std::string> args(argv + 1, argv + argc);
        if (args == std::vector<std::string>{"--uniform-floors"}) {
            d4s::uniform_controls();
            const auto credit = d4s::incremental_credit(d4s::read_floors(), d4s::baseline_context());
            std::cout << "D4_UNIFORM_A22_PASS pairs=3 triples=4 incremental_credit=" << credit.str() << std::endl;
            return 0;
        }
        if (args.size() == 4 && args[0] == "--stage" && args[2] == "--out") return d4s::run_stage(args[1], util::resolve(args[3]));
        const std::string usage = "usage: check_d4_slack [--base OUT/base]";
        std::string base;
        bool have_base = false;
        if (args.size() == 2 && args[0] == "--base") {
            base = util::resolve(args[1]);
            have_base = true;
        } else if (!args.empty()) {
            throw py::AssertionError(usage);
        }
        const std::string self = util::self_exe_path();   // the stage processes are copies of this program
        d4s::StageRunner runner = [self](const std::string& stage, const std::string& out) {
            d4s::StageOutput r;
            r.code = util::run_capture_split({self, "--stage", stage, "--out", out}, r.out, r.err);
            return r;
        };
        return d4s::check_d4_slack(have_base ? &base : nullptr, runner);
    });
}
