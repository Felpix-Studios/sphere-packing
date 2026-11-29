// File-system helpers for the graph steps: temporary folders, recursive copy and delete.
#pragma once
#include <string>
#include <vector>

namespace d4g {

std::string make_temp_dir(const std::string& prefix = "d4g", const std::string& dir = "");   // tempfile.mkdtemp(dir=...) (default $TMPDIR)
void remove_tree(const std::string& path);                       // shutil.rmtree(ignore_errors=True)
void copy_tree(const std::string& src, const std::string& dst, const std::vector<std::string>& ignore_names = {});  // shutil.copytree
std::vector<std::string> list_files_recursive(const std::string& root);   // sorted relative paths of regular files
std::string read_bytes_or_empty(const std::string& path);

// RAII temporary directory (tempfile.TemporaryDirectory)
struct TempDir {
    std::string path;
    explicit TempDir(const std::string& prefix = "d4g", const std::string& dir = "") : path(make_temp_dir(prefix, dir)) {}
    ~TempDir() { remove_tree(path); }
    TempDir(const TempDir&) = delete;
    TempDir& operator=(const TempDir&) = delete;
};

}  // namespace d4g
