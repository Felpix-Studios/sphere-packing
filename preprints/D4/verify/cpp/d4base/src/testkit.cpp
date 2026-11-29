#include "testkit.hpp"

#include <unistd.h>

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>

#include "pyerr.hpp"
#include "util.hpp"

namespace fs = std::filesystem;

namespace d4::testkit {

TempDir::TempDir() {
    const char* base = std::getenv("TMPDIR");
    std::string tmpl = std::string(base && *base ? base : "/tmp") + "/d4cpp_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    if (!::mkdtemp(buf.data())) throw py::Exception("cannot create a temporary folder under " + tmpl);
    path_ = buf.data();
}

TempDir::~TempDir() {
    std::error_code ec;
    fs::remove_all(path_, ec);
}

RunResult run_capture(const std::vector<std::string>& argv, const std::string& scratch_dir) {
    static int counter = 0;
    std::string log = scratch_dir + "/capture_" + std::to_string(::getpid()) + "_" + std::to_string(counter++) + ".log";
    int code = util::run(argv, log, false);
    std::string out = read_text(log);
    std::error_code ec;
    fs::remove(log, ec);
    return {code, out};
}

std::string read_text(const std::string& path) { return util::read_file(path); }

void write_text(const std::string& path, const std::string& text) { util::write_file(path, text); }

void copy_tree(const std::string& src, const std::string& dst, const std::string& skip_name) {
    fs::create_directories(dst);
    for (const auto& entry : fs::recursive_directory_iterator(src)) {
        fs::path rel = fs::relative(entry.path(), src);
        if (!skip_name.empty() && entry.path().filename() == skip_name) continue;
        fs::path target = fs::path(dst) / rel;
        if (entry.is_directory()) fs::create_directories(target);
        else fs::copy_file(entry.path(), target, fs::copy_options::overwrite_existing);
    }
}

void remove_tree(const std::string& path) {
    std::error_code ec;
    fs::remove_all(path, ec);
}

void remove_if_exists(const std::string& path) {
    std::error_code ec;
    fs::remove(path, ec);
}

js::Value load_json(const std::string& path) { return js::parse(read_text(path)); }

std::string dumps(const js::Value& v) { return js::dump(v); }

std::string lower(std::string s) {
    for (char& c : s)
        if (c >= 'A' && c <= 'Z') c = (char)(c - 'A' + 'a');
    return s;
}

bool contains_ci(const std::string& haystack, const std::string& needle) {
    return lower(haystack).find(lower(needle)) != std::string::npos;
}

std::string tail(const std::string& s, size_t n) { return s.size() <= n ? s : s.substr(s.size() - n); }

std::string pad_right(const std::string& s, size_t width) { return s.size() >= width ? s : s + std::string(width - s.size(), ' '); }

}  // namespace d4::testkit
