// The stage processes of step 26 and the main process that checks them.
#pragma once
#include <functional>
#include <string>

namespace d4s {

struct StageOutput {
    int code = 0;
    std::string out, err;   // captured stdout and stderr of the stage process
};
// launch(stage, out_dir) runs one stage ("residuals", "contacts", "graph-anchor", "shared00") so that out_dir/result.json
// exists afterwards, and returns its exit code and output. The release runner starts this program again.
using StageRunner = std::function<StageOutput(const std::string& stage, const std::string& out_dir)>;

// check_d4_slack.py main: `base` is the folder OUT/base of step 1 or null.
int check_d4_slack(const std::string* base, const StageRunner& launch);

// The body of one stage process (portable_stage.py STAGE --out DIR, portable_shared00.py --out DIR).
int run_stage(const std::string& name, const std::string& out_dir);

}  // namespace d4s
