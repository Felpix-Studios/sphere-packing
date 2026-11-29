#include "proc.hpp"

#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cerrno>
#include <cstdlib>
#include <cstring>

#include "pyerr.hpp"
#include "util.hpp"

extern char** environ;

namespace d4g {

std::string which(const std::string& name) {
    if (name.find('/') != std::string::npos) return util::is_file(name) && access(name.c_str(), X_OK) == 0 ? name : "";
    const char* path = std::getenv("PATH");
    std::string p = path ? path : "/usr/bin:/bin";
    size_t start = 0;
    while (start <= p.size()) {
        size_t end = p.find(':', start);
        if (end == std::string::npos) end = p.size();
        std::string dir = p.substr(start, end - start);
        if (dir.empty()) dir = ".";
        std::string cand = dir + "/" + name;
        if (util::is_file(cand) && access(cand.c_str(), X_OK) == 0) return cand;
        start = end + 1;
    }
    return "";
}

ProcResult run_proc(const std::vector<std::string>& argv, const ProcOptions& opt) {
    if (argv.empty()) throw py::ValueError("empty command");
    std::string exe = which(argv[0]);
    if (exe.empty()) throw py::RuntimeError("command not found: " + argv[0]);
    int in_pipe[2] = {-1, -1}, out_pipe[2], err_pipe[2];
    if (pipe(out_pipe) || pipe(err_pipe)) throw py::RuntimeError("pipe failed");
    bool feed_text = opt.stdin_path.empty() && opt.use_text;
    if (feed_text && pipe(in_pipe)) throw py::RuntimeError("pipe failed");
    std::vector<std::string> envs;
    for (char** e = environ; *e; ++e) {
        std::string s = *e;
        std::string key = s.substr(0, s.find('='));
        if (!opt.env.count(key)) envs.push_back(s);
    }
    for (const auto& [k, v] : opt.env) envs.push_back(k + "=" + v);
    pid_t pid = fork();
    if (pid < 0) throw py::RuntimeError("fork failed");
    if (pid == 0) {
        if (!opt.cwd.empty() && chdir(opt.cwd.c_str()) != 0) _exit(127);
        int in_fd;
        if (feed_text) in_fd = in_pipe[0];
        else in_fd = open(opt.stdin_path.empty() ? "/dev/null" : opt.stdin_path.c_str(), O_RDONLY);
        if (in_fd < 0) _exit(127);
        if (dup2(in_fd, 0) < 0 || dup2(out_pipe[1], 1) < 0 || dup2(err_pipe[1], 2) < 0) _exit(127);
        for (int fd = 3; fd < 256; ++fd) close(fd);
        std::vector<char*> av, ev;
        for (const auto& a : argv) av.push_back(const_cast<char*>(a.c_str()));
        av.push_back(nullptr);
        for (const auto& s : envs) ev.push_back(const_cast<char*>(s.c_str()));
        ev.push_back(nullptr);
        execve(exe.c_str(), av.data(), ev.data());
        _exit(127);
    }
    close(out_pipe[1]);
    close(err_pipe[1]);
    if (feed_text) close(in_pipe[0]);
    ProcResult r;
    size_t fed = 0;
    int fds_open = 2;
    int out_fd = out_pipe[0], err_fd = err_pipe[0], in_fd = feed_text ? in_pipe[1] : -1;
    if (feed_text) signal(SIGPIPE, SIG_IGN);
    if (feed_text && opt.stdin_text.empty()) { close(in_fd); in_fd = -1; }
    char buf[65536];
    bool io_failed = false;
    while (fds_open > 0) {
        struct pollfd pf[3];
        int n = 0, io = -1, ie = -1, ii = -1;
        if (out_fd >= 0) { pf[n] = {out_fd, POLLIN, 0}; io = n++; }
        if (err_fd >= 0) { pf[n] = {err_fd, POLLIN, 0}; ie = n++; }
        if (in_fd >= 0) { pf[n] = {in_fd, POLLOUT, 0}; ii = n++; }
        if (poll(pf, n, -1) < 0) { if (errno == EINTR) continue; io_failed = true; break; }
        for (int index = 0; index < n; ++index)
            if (pf[index].revents & POLLNVAL) io_failed = true;
        if (io_failed) break;
        if (io >= 0 && (pf[io].revents & (POLLIN | POLLHUP | POLLERR))) {
            ssize_t k = read(out_fd, buf, sizeof buf);
            if (k > 0) r.out.append(buf, k);
            else if (!k || errno != EINTR) { io_failed = k < 0; close(out_fd); out_fd = -1; --fds_open; }
        }
        if (ie >= 0 && (pf[ie].revents & (POLLIN | POLLHUP | POLLERR))) {
            ssize_t k = read(err_fd, buf, sizeof buf);
            if (k > 0) r.err.append(buf, k);
            else if (!k || errno != EINTR) { io_failed |= k < 0; close(err_fd); err_fd = -1; --fds_open; }
        }
        if (ii >= 0 && (pf[ii].revents & (POLLOUT | POLLERR | POLLHUP))) {
            ssize_t k = write(in_fd, opt.stdin_text.data() + fed, opt.stdin_text.size() - fed);
            if (k > 0) fed += k;
            if (k < 0 && errno == EINTR) continue;
            if (k < 0) io_failed = true;
            if (k < 0 || fed >= opt.stdin_text.size()) { close(in_fd); in_fd = -1; }
        }
        if (io_failed) break;
    }
    if (out_fd >= 0) close(out_fd);
    if (err_fd >= 0) close(err_fd);
    if (in_fd >= 0) close(in_fd);
    int status = 0;
    pid_t waited;
    do { waited = waitpid(pid, &status, 0); } while (waited < 0 && errno == EINTR);
    if (waited != pid) throw py::RuntimeError("waitpid failed: " + argv.front());
    if (!WIFEXITED(status)) throw py::RuntimeError("child did not exit normally: " + argv.front());
    if (io_failed) throw py::RuntimeError("child pipe failed: " + argv.front());
    r.code = WEXITSTATUS(status);
    return r;
}

}  // namespace d4g
