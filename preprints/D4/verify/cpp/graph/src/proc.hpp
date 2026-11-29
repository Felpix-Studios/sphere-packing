// Subprocess helper for the D4 graph steps: subprocess.run with stdin from a file or a string,
// separate stdout and stderr capture, optional working directory and environment overrides.
#pragma once
#include <map>
#include <string>
#include <vector>

namespace d4g {

struct ProcResult {
    int code = -1;          // normal exit only
    std::string out, err;
};

struct ProcOptions {
    std::string stdin_path;                      // file to feed to stdin ("" = /dev/null)
    std::string stdin_text;                      // used when stdin_path is empty and use_text is set
    bool use_text = false;
    std::string cwd;                             // "" = inherit
    std::map<std::string, std::string> env;      // overrides applied on top of the inherited environment
};

// Run argv (argv[0] is resolved through PATH when it has no slash) and wait.
ProcResult run_proc(const std::vector<std::string>& argv, const ProcOptions& opt = ProcOptions());

// shutil.which
std::string which(const std::string& name);

}  // namespace d4g
