#include "sat.hpp"

#include <algorithm>
#include <cerrno>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <fcntl.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include "fsx.hpp"
#include "pyerr.hpp"
#include "util.hpp"

namespace d4g {
namespace {

struct BinaryDrat {
    bool in_record = false, addition = false, has_literal = false, derived_empty = false;
    unsigned shift = 0;
    uint32_t value = 0;

    void consume(const unsigned char* bytes, size_t size) {
        for (size_t index = 0; index < size; ++index) {
            unsigned byte = bytes[index];
            if (!in_record) {
                if (byte != 'a' && byte != 'd') throw py::ValueError("invalid binary DRAT record prefix");
                in_record = true;
                addition = byte == 'a';
                has_literal = false;
            } else if (!byte && !shift) {
                if (addition && !has_literal) derived_empty = true;
                in_record = false;
            } else {
                if ((!byte && shift) || (shift == 28 && byte > 7)) throw py::ValueError("overlong or overflowing binary DRAT literal");
                value |= uint32_t(byte & 127) << shift;
                if (byte & 128) shift += 7;
                else {
                    if (value < 2) throw py::ValueError("invalid binary DRAT literal");
                    has_literal = true;
                    shift = value = 0;
                }
            }
        }
    }
};

void relay(int input, int output) {
    BinaryDrat grammar;
    unsigned char buffer[65536];
    for (;;) {
        ssize_t count = read(input, buffer, sizeof buffer);
        if (count < 0 && errno == EINTR) continue;
        if (count < 0) throw py::RuntimeError("binary proof read failed");
        if (!count) break;
        grammar.consume(buffer, size_t(count));
        for (ssize_t sent = 0; sent < count;) {
            ssize_t written = write(output, buffer + sent, size_t(count - sent));
            if (written < 0 && errno == EINTR) continue;
            if (written <= 0) throw py::RuntimeError("binary proof write failed");
            sent += written;
        }
    }
    py::require(!grammar.in_record && grammar.derived_empty, "incomplete binary DRAT stream or missing empty addition");
}

struct Descriptor {
    int fd;
    explicit Descriptor(int opened) : fd(opened) { py::require(fd >= 0, "seed stream descriptor setup failed"); }
    Descriptor(const Descriptor&) = delete;
    void reset() { if (fd >= 0) { close(fd); fd = -1; } }
    ~Descriptor() { reset(); }
};

struct Child {
    pid_t pid = -1;
    ~Child() {
        if (pid <= 0) return;
        kill(pid, SIGKILL);
        while (waitpid(pid, nullptr, 0) < 0 && errno == EINTR) {}
    }
    bool finished(int expected, const std::string& name) {
        if (pid <= 0) return false;
        int status;
        pid_t waited = waitpid(pid, &status, WNOHANG);
        if (!waited || (waited < 0 && errno == EINTR)) return false;
        if (waited != pid) {
            if (errno == ECHILD) pid = -1;
            throw py::RuntimeError("waitpid failed: " + name);
        }
        pid = -1;
        py::require(WIFEXITED(status) && WEXITSTATUS(status) == expected, name + " failed (wait status " + std::to_string(status) + ")");
        return true;
    }
};

void redirect(int target, const std::string& path) {
    int file = open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL, 0600);
    if (file < 0 || dup2(file, target) < 0) _exit(127);
    if (file != target) close(file);
}

void limit_logs() {
    struct rlimit limit;
    if (getrlimit(RLIMIT_FSIZE, &limit)) _exit(127);
    limit.rlim_cur = std::min<rlim_t>(limit.rlim_cur, 1024 * 1024);
    if (setrlimit(RLIMIT_FSIZE, &limit)) _exit(127);
}

std::vector<std::string> statuses(const std::string& path) {
    std::vector<std::string> result;
    for (const auto& line : splitlines(util::read_file(path)))
        if (line.compare(0, 2, "s ") == 0) result.push_back(line);
    return result;
}
}

SolveResult stream_seed_unsat(const std::string& formula, const std::string& scratch, int limit) {
    const std::string solver = cadical_path(), checker = drat_trim_path(), seconds = std::to_string(limit);
    py::require(!solver.empty() && !checker.empty(), "missing seed solver or checker");
    TempDir job("stream", scratch);
    const std::string fifo = job.path + "/proof.fifo", solved = job.path + "/solver", checked = job.path + "/checker";
    py::require(mkfifo(fifo.c_str(), 0600) == 0, "mkfifo failed");
    Descriptor input(open(fifo.c_str(), O_RDONLY | O_NONBLOCK));
    Descriptor until_solver_exit(open(fifo.c_str(), O_WRONLY | O_NONBLOCK));
    py::require(fcntl(input.fd, F_SETFL, 0) != -1, "blocking FIFO setup failed");
    int pipefd[2];
    py::require(pipe(pipefd) == 0, "checker pipe failed");
    Descriptor reader(pipefd[0]), writer(pipefd[1]);
    Child producer, consumer, validator;
    consumer.pid = fork();
    py::require(consumer.pid >= 0, "fork checker failed");
    if (!consumer.pid) {
        if (dup2(reader.fd, STDIN_FILENO) < 0) _exit(127);
        reader.reset(); writer.reset(); input.reset(); until_solver_exit.reset();
        limit_logs(); redirect(1, checked); redirect(2, checked + ".err");
        execl(checker.c_str(), checker.c_str(), formula.c_str(), "-i", "-t", seconds.c_str(), static_cast<char*>(nullptr));
        _exit(127);
    }
    reader.reset();
    validator.pid = fork();
    py::require(validator.pid >= 0, "fork binary validator failed");
    if (!validator.pid) {
        until_solver_exit.reset();
        try { relay(input.fd, writer.fd); }
        catch (const std::exception& error) { std::fprintf(stderr, "%s\n", error.what()); _exit(1); }
        _exit(0);
    }
    writer.reset(); input.reset();
    producer.pid = fork();
    py::require(producer.pid >= 0, "fork solver failed");
    if (!producer.pid) {
        until_solver_exit.reset();
        limit_logs(); redirect(1, solved); redirect(2, solved + ".err");
        execl(solver.c_str(), solver.c_str(), "-q", "--binary", formula.c_str(), fifo.c_str(), static_cast<char*>(nullptr));
        _exit(127);
    }
    SolveResult result;
    while (producer.pid > 0 || consumer.pid > 0 || validator.pid > 0) {
        if (producer.finished(20, "seed solver")) {
            result.solver_code = 20;
            result.verdict = statuses(solved);
            py::require(result.verdict == std::vector<std::string>{"s UNSATISFIABLE"}, "expected seed UNSAT verdict");
            until_solver_exit.reset();
        }
        validator.finished(0, "binary proof validator");
        if (consumer.finished(0, "seed DRAT checker")) {
            py::require(result.solver_code == 20, "seed checker exited before proof EOF");
            result.drat_code = 0;
            result.drat = statuses(checked);
            py::require(result.drat == std::vector<std::string>{"s VERIFIED"}, "expected seed DRAT verification");
        }
        if (producer.pid > 0 || consumer.pid > 0 || validator.pid > 0) usleep(20000);
    }
    return result;
}
}
