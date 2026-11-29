// Mirrors verify/verify_all.py: rerun every computation behind the D4 bound, then assemble it.
// Usage: verify_all --out NEW_DIR [--workers N]
// Each job is a child process (the C++ checkers in the same folder as this binary) whose
// output goes to NEW_DIR/logs/NAME.log, ending with "exit CODE".
#include <unistd.h>

#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <thread>

#include "d4common.hpp"
#include "d4main.hpp"
#include "json.hpp"
#include "pyerr.hpp"
#include "pyfloat.hpp"
#include "util.hpp"

namespace {

struct Job {
    std::string name;
    std::vector<std::string> cmd;
    std::string log;
};

const char* const RADIAL[] = {"CC27_mid", "OS25_a14", "OS27_in", "OS24_far", "OS29"};

std::string pad(const std::string& s, size_t w) { return s.size() >= w ? s : s + std::string(w - s.size(), ' '); }

std::string join_cmd(const std::vector<std::string>& cmd) {
    std::string s;
    for (size_t i = 0; i < cmd.size(); i++) s += (i ? " " : "") + cmd[i];
    return s;
}

std::vector<Job> jobs(const std::string& pkg, const std::string& out) {
    std::string bin = util::self_exe_dir();
    std::string os_exe = util::join(bin, "verify_order_stat");
    std::string typed_exe = util::join(bin, "verify_typed");
    std::vector<Job> result;
    for (const char* name : RADIAL) {
        std::string n = name;
        result.push_back({"order_stat_" + n,
                          {os_exe, util::join(pkg, "data/order_stat/" + n + ".json"), util::join(out, "order_stat/" + n + ".verified.json")},
                          util::join(out, "logs/order_stat_" + n + ".log")});
    }
    result.push_back({"order_stat_negative_controls", {util::join(bin, "test_verifier")}, util::join(out, "logs/order_stat_negative_controls.log")});
    result.push_back({"typed_negative_controls", {util::join(bin, "test_controls")}, util::join(out, "logs/typed_negative_controls.log")});
    // sorted(glob("*_a*_0.cert.json")): count only
    std::string fam_dir = util::join(pkg, "data/families");
    size_t certs = 0;
    for (const std::string& f : util::list_dir(fam_dir)) {
        const std::string suffix = "_0.cert.json";
        size_t a = f.find("_a");
        if (a != std::string::npos && f.size() > suffix.size() && f.compare(f.size() - suffix.size(), suffix.size(), suffix) == 0 && a + 2 < f.size() - suffix.size() + 1) certs++;
    }
    const size_t expected = 11 + 27;
    if (certs != expected) {
        d4::exit_message("expected " + std::to_string(expected) + " family certificates in data/families, found " + std::to_string(certs));
    }
    struct Family { const char* name; int size; int first, last; };
    for (Family fam : {Family{"G25w", 25, 15, 25}, Family{"F27b", 26, 0, 26}}) {
        for (int a = fam.last; a >= fam.first; a--) {         // large a takes longest
            std::string cert = util::join(pkg, std::string("data/families/") + fam.name + "_a" + std::to_string(a) + "_0.cert.json");
            if (!util::exists(cert)) d4::exit_message("missing " + cert);
            std::string vectors = "[[" + std::to_string(a) + "," + std::to_string(fam.size - a) + "]]";
            std::string stem = std::string(fam.name) + "_a" + std::to_string(a);
            result.push_back({stem, {typed_exe, cert, vectors, util::join(out, "families/" + stem + ".verified.json")},
                              util::join(out, "logs/" + stem + ".log")});
        }
    }
    return result;
}

void append_text(const std::string& path, const std::string& text) {
    FILE* f = std::fopen(path.c_str(), "ab");
    if (!f) throw py::Exception("cannot write " + path);
    std::fwrite(text.data(), 1, text.size(), f);
    std::fclose(f);
}

struct Running {
    size_t index;
    int pid;
    double start;
};

// run(job) for jobs executed one after another (assembly and its controls)
int run_one(const Job& job) {
    util::write_file(job.log, "$ " + join_cmd(job.cmd) + "\n");
    int code = util::run(job.cmd, job.log, true);
    append_text(job.log, "exit " + std::to_string(code) + "\n");
    return code;
}

int verify_all_main(int argc, char** argv) {
    std::string out_arg;
    int workers = 2;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--out" && i + 1 < argc) out_arg = argv[++i];
        else if (a == "--workers" && i + 1 < argc) workers = std::atoi(argv[++i]);
        else {
            std::cerr << "usage: verify_all --out NEW_DIR [--workers N]" << std::endl;
            return 2;
        }
    }
    if (out_arg.empty()) {
        std::cerr << "usage: verify_all --out NEW_DIR [--workers N]\nverify_all: error: the following arguments are required: --out" << std::endl;
        return 2;
    }
    std::string pkg = d4::package_root();
    std::string out = util::resolve(out_arg);
    if (util::exists(out) && !util::list_dir(out).empty()) d4::exit_message(out + " is not empty; use a new directory");
    for (const char* sub : {"logs", "order_stat", "families"}) util::mkdirs(util::join(out, sub));
    for (const char* var : {"OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"}) ::setenv(var, "1", 1);
    if (::chdir(pkg.c_str()) != 0) throw py::Exception("cannot change to " + pkg);

    double t0 = util::now();
    std::vector<Job> all_jobs = jobs(pkg, out);
    std::cout << all_jobs.size() << " jobs, " << workers << " workers, output " << out << std::endl;
    std::vector<std::string> failures;
    {
        // ThreadPoolExecutor(max_workers).map: jobs start in order, results print in order
        std::vector<int> code(all_jobs.size(), -1);
        std::vector<double> secs(all_jobs.size(), 0.0);
        std::vector<char> done(all_jobs.size(), 0);
        std::vector<Running> running;
        size_t next_start = 0, next_print = 0;
        while (next_print < all_jobs.size()) {
            while (next_start < all_jobs.size() && (int)running.size() < workers) {
                const Job& j = all_jobs[next_start];
                util::write_file(j.log, "$ " + join_cmd(j.cmd) + "\n");
                int pid = util::spawn(j.cmd, j.log, true);
                running.push_back({next_start, pid, util::now()});
                next_start++;
            }
            for (size_t r = 0; r < running.size();) {
                int rc = util::poll(running[r].pid);
                if (rc >= 0) {
                    size_t idx = running[r].index;
                    append_text(all_jobs[idx].log, "exit " + std::to_string(rc) + "\n");
                    code[idx] = rc;
                    secs[idx] = util::now() - running[r].start;
                    done[idx] = 1;
                    running.erase(running.begin() + (long)r);
                } else {
                    r++;
                }
            }
            while (next_print < all_jobs.size() && done[next_print]) {
                char buf[64];
                std::snprintf(buf, sizeof buf, "%7.1f", secs[next_print]);
                std::cout << "  " << pad(all_jobs[next_print].name, 32) << " exit " << code[next_print] << "  " << buf << " s" << std::endl;
                if (code[next_print] != 0) failures.push_back(all_jobs[next_print].name);
                next_print++;
            }
            if (next_print < all_jobs.size()) std::this_thread::sleep_for(std::chrono::milliseconds(20));
        }
    }
    if (!failures.empty()) {
        std::string s = "FAILED: ";
        for (size_t i = 0; i < failures.size(); i++) s += (i ? ", " : "") + failures[i];
        std::cout << s << std::endl;
        return 1;
    }
    std::string bin = util::self_exe_dir();
    int code = run_one({"assemble", {util::join(bin, "assemble"), out}, util::join(out, "logs/assemble.log")});
    std::cout << util::read_file(util::join(out, "logs/assemble.log")) << std::endl;
    if (code == 0) {
        code = run_one({"assemble_negative_controls", {util::join(bin, "test_assemble"), out}, util::join(out, "logs/assemble_negative_controls.log")});
        std::cout << util::read_file(util::join(out, "logs/assemble_negative_controls.log")) << std::endl;
    }
    char wall[64];
    std::snprintf(wall, sizeof wall, "%.0f", util::now() - t0);
    std::cout << "wall time " << wall << " s" << std::endl;
    std::cout << "D4 VERIFICATION: " << (code == 0 ? "PASS" : "FAIL") << std::endl;
    return code;
}

}  // namespace

int main(int argc, char** argv) {
    return d4::guarded_main([&] {
        d4::init_environment();
        return verify_all_main(argc, argv);
    });
}
