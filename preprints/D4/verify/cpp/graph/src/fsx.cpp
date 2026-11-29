#include "fsx.hpp"

#include <dirent.h>
#include <sys/stat.h>
#include <unistd.h>

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <fstream>

#include "pyerr.hpp"
#include "util.hpp"

namespace d4g {

std::string make_temp_dir(const std::string& prefix, const std::string& dir) {
    const char* t = std::getenv("TMPDIR");
    std::string base = !dir.empty() ? dir : ((t && *t) ? t : "/tmp");
    while (base.size() > 1 && base.back() == '/') base.pop_back();
    std::string templ = base + "/" + prefix + "XXXXXX";
    std::vector<char> buf(templ.begin(), templ.end());
    buf.push_back('\0');
    if (!mkdtemp(buf.data())) throw py::RuntimeError("mkdtemp failed in " + base);
    return std::string(buf.data());
}

void remove_tree(const std::string& path) {
    struct stat st;
    if (lstat(path.c_str(), &st) != 0) return;
    if (S_ISDIR(st.st_mode)) {
        DIR* d = opendir(path.c_str());
        if (d) {
            while (dirent* e = readdir(d)) {
                std::string name = e->d_name;
                if (name == "." || name == "..") continue;
                remove_tree(path + "/" + name);
            }
            closedir(d);
        }
        rmdir(path.c_str());
    } else {
        unlink(path.c_str());
    }
}

void copy_tree(const std::string& src, const std::string& dst, const std::vector<std::string>& ignore) {
    util::mkdirs(dst);
    for (const std::string& name : util::list_dir(src)) {
        if (std::find(ignore.begin(), ignore.end(), name) != ignore.end()) continue;
        std::string s = src + "/" + name, d = dst + "/" + name;
        if (util::is_dir(s)) copy_tree(s, d, ignore);
        else util::write_file(d, util::read_file(s));
    }
}

static void walk(const std::string& root, const std::string& rel, std::vector<std::string>& out) {
    std::string dir = rel.empty() ? root : root + "/" + rel;
    for (const std::string& name : util::list_dir(dir)) {
        std::string r = rel.empty() ? name : rel + "/" + name;
        std::string full = root + "/" + r;
        if (util::is_dir(full)) walk(root, r, out);
        else if (util::is_file(full)) out.push_back(r);
    }
}

std::vector<std::string> list_files_recursive(const std::string& root) {
    std::vector<std::string> out;
    walk(root, "", out);
    std::sort(out.begin(), out.end());
    return out;
}

std::string read_bytes_or_empty(const std::string& path) { return util::is_file(path) ? util::read_file(path) : ""; }

}  // namespace d4g
