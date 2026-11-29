// Helpers for the control suites (test_verifier, test_controls, test_assemble): temporary
// folders, child processes with captured output, and small JSON edits.
#pragma once
#include <string>
#include <vector>

#include "json.hpp"

namespace d4::testkit {

// tempfile.TemporaryDirectory(): created under $TMPDIR (or /tmp), removed with its contents.
class TempDir {
public:
    TempDir();
    ~TempDir();
    TempDir(const TempDir&) = delete;
    TempDir& operator=(const TempDir&) = delete;
    const std::string& path() const { return path_; }
private:
    std::string path_;
};

struct RunResult {
    int code;
    std::string output;     // stdout and stderr together
};

// subprocess.run(argv, capture_output=True, text=True), output = stdout + stderr
RunResult run_capture(const std::vector<std::string>& argv, const std::string& scratch_dir);

std::string read_text(const std::string& path);
void write_text(const std::string& path, const std::string& text);
void copy_tree(const std::string& src, const std::string& dst, const std::string& skip_name = "");
void remove_tree(const std::string& path);
void remove_if_exists(const std::string& path);

// json.loads (non-strict) and json.dumps (default separators) of a file
js::Value load_json(const std::string& path);
std::string dumps(const js::Value& v);

std::string lower(std::string s);
bool contains_ci(const std::string& haystack, const std::string& needle);   // needle.lower() in haystack.lower()
std::string tail(const std::string& s, size_t n);                           // s[-n:]
std::string pad_right(const std::string& s, size_t width);                  // f"{s:{width}s}"

}  // namespace d4::testkit
