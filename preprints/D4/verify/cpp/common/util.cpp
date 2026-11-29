#include "util.hpp"

#include <dirent.h>
#include <fcntl.h>
#include <limits.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <cerrno>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>

#include "pyerr.hpp"

extern char** environ;

// Path of the running executable. macOS: _NSGetExecutablePath (declared here, so the Apple header
// that GCC cannot parse is not included). Linux: the /proc/self/exe link. Any other system does not compile.
#if defined(__APPLE__)
extern "C" int _NSGetExecutablePath(char* buf, uint32_t* bufsize);
#elif defined(__linux__)
// readlink is in unistd.h
#else
#error "util.cpp: no way to find the running executable on this platform (supported: macOS, Linux)"
#endif

namespace util {

// ---------------------------------------------------------------- SHA-256

namespace {
const uint32_t K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};
inline uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
}  // namespace

std::string sha256_hex(const std::string& data) {
    uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    std::string m = data;
    uint64_t bitlen = (uint64_t)data.size() * 8;
    m.push_back((char)0x80);
    while (m.size() % 64 != 56) m.push_back('\0');
    for (int i = 7; i >= 0; i--) m.push_back((char)((bitlen >> (8 * i)) & 0xff));
    uint32_t w[64];
    for (size_t off = 0; off < m.size(); off += 64) {
        for (int i = 0; i < 16; i++) {
            const unsigned char* p = (const unsigned char*)m.data() + off + 4 * i;
            w[i] = (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >> 3);
            uint32_t s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16] + s0 + w[i - 7] + s1;
        }
        uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], hh = h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ (~e & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t mj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + mj;
            hh = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
        }
        h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
    }
    char out[65];
    for (int i = 0; i < 8; i++) std::snprintf(out + 8 * i, 9, "%08x", h[i]);
    return std::string(out, 64);
}

std::string sha256_file(const std::string& path) { return sha256_hex(read_file(path)); }

// ---------------------------------------------------------------- files

std::string read_file(const std::string& path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw py::Exception("FileNotFoundError: [Errno 2] No such file or directory: '" + path + "'");
    std::ostringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

void write_file(const std::string& path, const std::string& data) {
    std::ofstream out(path, std::ios::binary | std::ios::trunc);
    if (!out) throw py::Exception("cannot write " + path);
    out.write(data.data(), (std::streamsize)data.size());
    out.close();
    if (!out) throw py::Exception("write failed: " + path);
}

void write_atomic(const std::string& path, const std::string& data) {
    std::string tmp = path + ".tmp";
    write_file(tmp, data);
    if (std::rename(tmp.c_str(), path.c_str()) != 0) throw py::Exception("rename failed: " + path);
}

bool exists(const std::string& path) { struct stat st; return ::stat(path.c_str(), &st) == 0; }
bool is_file(const std::string& path) { struct stat st; return ::stat(path.c_str(), &st) == 0 && S_ISREG(st.st_mode); }
bool is_dir(const std::string& path) { struct stat st; return ::stat(path.c_str(), &st) == 0 && S_ISDIR(st.st_mode); }

void mkdirs(const std::string& path) {
    if (path.empty() || is_dir(path)) return;
    mkdirs(parent(path));
    if (::mkdir(path.c_str(), 0777) != 0 && errno != EEXIST) throw py::Exception("mkdir failed: " + path);
}

void mkdir_new(const std::string& path) {
    if (exists(path)) throw py::Exception("FileExistsError: " + path);
    mkdirs(path);
}

std::string resolve(const std::string& path) {
    char buf[PATH_MAX];
    if (::realpath(path.c_str(), buf)) return buf;
    // Non-strict: resolve the existing parent, append the rest.
    std::string p = path;
    if (p.empty() || p[0] != '/') {
        char cwd[PATH_MAX];
        if (!::getcwd(cwd, sizeof cwd)) throw py::Exception("getcwd failed");
        p = std::string(cwd) + "/" + p;
    }
    std::string par = parent(p), base = basename(p);
    if (par == p) return p;
    return join(resolve(par), base);
}

std::string parent(const std::string& path) {
    size_t k = path.find_last_of('/');
    if (k == std::string::npos) return ".";
    if (k == 0) return "/";
    return path.substr(0, k);
}

std::string join(const std::string& a, const std::string& b) {
    if (!b.empty() && b[0] == '/') return b;
    if (a.empty()) return b;
    if (a.back() == '/') return a + b;
    return a + "/" + b;
}

std::string basename(const std::string& path) {
    size_t k = path.find_last_of('/');
    return k == std::string::npos ? path : path.substr(k + 1);
}

std::vector<std::string> list_dir(const std::string& path) {
    std::vector<std::string> out;
    DIR* d = ::opendir(path.c_str());
    if (!d) return out;
    while (struct dirent* e = ::readdir(d)) {
        std::string n = e->d_name;
        if (n != "." && n != "..") out.push_back(n);
    }
    ::closedir(d);
    std::sort(out.begin(), out.end());
    return out;
}

void remove_file(const std::string& path, bool missing_ok) {
    if (::unlink(path.c_str()) != 0 && !(missing_ok && errno == ENOENT)) throw py::Exception("unlink failed: " + path);
}

bool create_exclusive(const std::string& path) {
    int fd = ::open(path.c_str(), O_CREAT | O_EXCL | O_WRONLY, 0644);
    if (fd < 0) {
        if (errno == EEXIST) return false;
        throw py::Exception("open failed: " + path);
    }
    ::close(fd);
    return true;
}

double now() {
    struct timeval tv;
    ::gettimeofday(&tv, nullptr);
    return (double)tv.tv_sec + (double)tv.tv_usec * 1e-6;
}

// ---------------------------------------------------------------- processes

namespace {
int decode_status(int status) {
    if (WIFEXITED(status)) return WEXITSTATUS(status);
    if (WIFSIGNALED(status)) return 128 + WTERMSIG(status);
    return 1;
}
}  // namespace

int spawn(const std::vector<std::string>& argv, const std::string& log_path, bool append) {
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    if (!log_path.empty()) {
        int flags = O_WRONLY | O_CREAT | (append ? O_APPEND : O_TRUNC);
        posix_spawn_file_actions_addopen(&fa, 1, log_path.c_str(), flags, 0644);
        posix_spawn_file_actions_adddup2(&fa, 1, 2);
    }
    std::vector<char*> args;
    for (const auto& a : argv) args.push_back(const_cast<char*>(a.c_str()));
    args.push_back(nullptr);
    pid_t pid;
    int rc = posix_spawnp(&pid, args[0], &fa, nullptr, args.data(), environ);
    posix_spawn_file_actions_destroy(&fa);
    if (rc != 0) throw py::Exception("cannot start " + argv[0] + ": " + std::strerror(rc));
    return pid;
}

int poll(int pid) {
    int status = 0;
    pid_t r = ::waitpid(pid, &status, WNOHANG);
    if (r == 0) return -1;
    if (r < 0) throw py::Exception("waitpid failed");
    return decode_status(status);
}

int wait(int pid) {
    int status = 0;
    while (::waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) throw py::Exception("waitpid failed");
    }
    return decode_status(status);
}

void terminate(int pid) { ::kill(pid, SIGTERM); }

int run(const std::vector<std::string>& argv, const std::string& log_path, bool append) {
    return wait(spawn(argv, log_path, append));
}

std::string temp_dir() {
    const char* t = ::getenv("TMPDIR");
    std::string dir = (t && *t) ? t : "/tmp";
    while (dir.size() > 1 && dir.back() == '/') dir.pop_back();
    return dir;
}

std::string make_temp_dir(const std::string& stem) {
    std::string tmpl = temp_dir() + "/" + stem + "XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    if (::mkdtemp(buf.data()) == nullptr) throw py::Exception("cannot create a temporary directory in " + temp_dir() + ": " + std::strerror(errno));
    return std::string(buf.data());
}

namespace {
std::string make_temp(const char* stem) {
    std::string tmpl = temp_dir() + "/" + stem + "_XXXXXX";
    std::vector<char> buf(tmpl.begin(), tmpl.end());
    buf.push_back('\0');
    int fd = ::mkstemp(buf.data());
    if (fd < 0) throw py::Exception("cannot create a temporary file in " + temp_dir() + ": " + std::strerror(errno));
    ::close(fd);
    return std::string(buf.data());
}
}  // namespace

int run_capture(const std::vector<std::string>& argv, std::string& output) {
    std::string tmp = make_temp("cppport_capture");
    int rc;
    try {
        rc = run(argv, tmp, false);
        output = read_file(tmp);
    } catch (...) {
        ::unlink(tmp.c_str());
        throw;
    }
    ::unlink(tmp.c_str());
    return rc;
}

int run_capture_split(const std::vector<std::string>& argv, std::string& out, std::string& err) {
    std::string tmp_out = make_temp("cppport_out"), tmp_err = make_temp("cppport_err");
    int rc;
    try {
        posix_spawn_file_actions_t fa;
        posix_spawn_file_actions_init(&fa);
        posix_spawn_file_actions_addopen(&fa, 1, tmp_out.c_str(), O_WRONLY | O_TRUNC, 0644);
        posix_spawn_file_actions_addopen(&fa, 2, tmp_err.c_str(), O_WRONLY | O_TRUNC, 0644);
        std::vector<char*> args;
        for (const auto& a : argv) args.push_back(const_cast<char*>(a.c_str()));
        args.push_back(nullptr);
        pid_t pid;
        int sr = posix_spawnp(&pid, args[0], &fa, nullptr, args.data(), environ);
        posix_spawn_file_actions_destroy(&fa);
        if (sr != 0) throw py::Exception("cannot start " + argv[0] + ": " + std::strerror(sr));
        rc = wait(pid);
        out = read_file(tmp_out);
        err = read_file(tmp_err);
    } catch (...) {
        ::unlink(tmp_out.c_str());
        ::unlink(tmp_err.c_str());
        throw;
    }
    ::unlink(tmp_out.c_str());
    ::unlink(tmp_err.c_str());
    return rc;
}

std::string self_exe_path() {
    char buf[PATH_MAX];
#if defined(__APPLE__)
    uint32_t size = sizeof buf;
    if (_NSGetExecutablePath(buf, &size) != 0) throw py::Exception("cannot locate executable");
#else
    ssize_t n = ::readlink("/proc/self/exe", buf, sizeof buf - 1);
    if (n <= 0 || n >= (ssize_t)sizeof buf - 1) throw py::Exception("cannot locate executable (/proc/self/exe)");
    buf[n] = '\0';
#endif
    std::string path = resolve(buf);
    if (!is_file(path)) throw py::Exception("cannot locate executable: " + path + " is not a file");
    return path;
}

std::string self_exe_dir() { return parent(self_exe_path()); }

}  // namespace util
