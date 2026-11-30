// d4_run_all: the C++ driver of the D4 package check (the port of verify/run_all.py).
//
//   d4_run_all --out NEW_EMPTY_FOLDER [--jobs N] [--workers W] [--quick] [--second-checker]
//
// OUT must not exist yet and must lie outside the package. Each step's output goes to OUT/logs/<step>.log. A step
// passes only if it exits 0 and prints its expected status, or, for regenerated receipts, if its output equals the
// shipped receipt. The driver runs all steps, prints a summary and exits 1 if any step failed. It never skips a step
// silently: a step whose program is missing is a failed step.
//
// The 27 steps run as 30 rows (step 21 is four processes over disjoint groups of its 15 claims). Scheduling,
// log layout, summary.json and the final line follow run_all.py. The programs:
//   steps 1 to 5   verify/cpp/d4base/bin/{verify_all, verify_order_stat, link_base, check_d4_target, current_d4}
//   steps 6 to 25  verify/cpp/graph/bin/d4graph stepNN
//   step 26        verify/cpp/slack/bin/check_d4_slack
#ifdef NDEBUG
#error "the proof checks must not be compiled with NDEBUG (the analog of refusing python -O)"
#endif
#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "json.hpp"
#include "pyerr.hpp"
#include "seed_claims.hpp"
#include "util.hpp"

extern char** environ;

namespace {

const char* const G = "verify/graph/work/active/g-a74ebb3957e4";
const char* const P = "verify/graph/work/completed/2026-11-25-checkpoint8-verification";

struct Row {
    std::string key, name;
    std::string program;                 // absolute path
    std::vector<std::string> args;
    std::string check_kind, check_value; // token, equals, json
    bool is_long = false;
    int cores = 1;
    std::vector<std::string> needs;
    double seconds = 0.0;
};

struct Running {
    pid_t pid;
    std::string out_file, err_file;
    double start;
    size_t row;
};

std::string PKG, CPP;

std::string join(const std::string& a, const std::string& b) { return util::join(a, b); }

const std::string NOT_PROVED_BY_QUICK =
    "QUICK CHECK ONLY. Not checked: the 43 base certificates and the sixth radial kernel (steps 1, 2), "
    "their link to the branch table (3), the three- and four-anchor banks (19, 20), the triangle seed "
    "values (21), the W287 exclusions (22), the census rule proofs (25), the slack floors (26) and the full-cell endpoint (27). "
    "Only a run without --quick verifies the bound.";

const std::map<std::string, std::vector<std::string>> SEED_GROUPS = {
    {"21a", {"17,4,11"}},
    {"21b", {"16,4,9"}},
    {"21c", {"13,3,16"}},
    {"21d", {"9,2,13", "9,2,14,sat", "10,3,4", "10,3,5,sat", "11,3,7", "11,3,8,sat", "12,3,10", "14,4,4", "14,4,5,sat", "15,4,7", "16,4,6", "13,3,15"}}};

int estimate(const std::string& key) {
    static const std::map<std::string, int> E = {{"01", 200}, {"02", 285}, {"19", 252}, {"20", 520}, {"22", 523}, {"25", 220}, {"26", 230},
                                                 {"21a", 600}, {"21b", 300}, {"21c", 240}, {"21d", 180}};
    auto it = E.find(key);
    return it == E.end() ? 10 : it->second;
}

std::vector<std::string> needs_of(const std::string& key) {
    if (key == "03") return {"01", "02"};
    if (key == "26") return {"01"};
    if (key == "27") return {"03", "04", "05"};
    return {};
}

bool valid_utf8(const std::string& s) {
    size_t i = 0, n = s.size();
    while (i < n) {
        unsigned char c = s[i];
        size_t len = c < 0x80 ? 1 : (c >> 5) == 6 ? 2 : (c >> 4) == 14 ? 3 : (c >> 3) == 30 ? 4 : 0;
        if (!len || i + len > n) return false;
        for (size_t k = 1; k < len; ++k)
            if (((unsigned char)s[i + k] >> 6) != 2) return false;
        if (len == 2 && c < 0xC2) return false;
        if (len == 3) {
            unsigned cp = ((c & 15) << 12) | (((unsigned char)s[i + 1] & 63) << 6) | ((unsigned char)s[i + 2] & 63);
            if (cp < 0x800 || (cp >= 0xD800 && cp <= 0xDFFF)) return false;
        }
        if (len == 4) {
            unsigned cp = ((c & 7) << 18) | (((unsigned char)s[i + 1] & 63) << 12) | (((unsigned char)s[i + 2] & 63) << 6) | ((unsigned char)s[i + 3] & 63);
            if (cp < 0x10000 || cp > 0x10FFFF) return false;
        }
        i += len;
    }
    return true;
}

bool passed(const Row& row, const std::string& out) {
    if (row.check_kind == "token") return out.find(row.check_value) != std::string::npos;
    std::string shipped = util::read_file(join(PKG, row.check_value));
    if (row.check_kind == "equals") return out == shipped;
    return js::equal(js::parse(out), js::parse(shipped));   // json.loads(stdout) == json.loads(shipped)
}

std::vector<Row> steps(const std::string& out, int workers, bool second_checker) {
    std::string base = join(out, "base"), blend = join(out, "blend.verified.json");
    std::string d4base = join(CPP, "d4base/bin"), graph = join(CPP, "graph/bin/d4graph"), slack = join(CPP, "slack/bin/check_d4_slack");
    std::vector<Row> v;
    auto add = [&](const std::string& name, const std::string& program, std::vector<std::string> args, const std::string& kind,
                   const std::string& value, bool is_long) {
        Row r;
        r.key = name.substr(0, 2);
        r.name = name;
        r.program = program;
        r.args = std::move(args);
        r.check_kind = kind;
        r.check_value = value;
        r.is_long = is_long;
        v.push_back(r);
    };
    std::string g = G, p = P;
    add("01 base certificates", join(d4base, "verify_all"), {"--out", base, "--workers", std::to_string(workers)}, "token", "D4 VERIFICATION: PASS", true);
    add("02 sixth radial kernel", join(d4base, "verify_order_stat"), {"data/radial_blend/CC27_D16_r5_blend30.json", blend}, "token", "PASS: kernel and 3 radial bounds hold", true);
    add("03 link base to branch table", join(d4base, "link_base"), {base, blend}, "token", "D4_BASE_LINK_PASS", true);
    add("04 final assembly", join(d4base, "check_d4_target"), {}, "token", "\"strict_ceiling\": \"0.628071145232134\"", false);
    add("05 second final assembly", join(d4base, "current_d4"), {}, "json", "data/v36-endpoint.json", false);
    add("06 census window and short exclusions", graph, {"step06"}, "equals", g + "/D4/reconstruction.json", false);
    add("07 census survivors from transcript", graph, {"step07"}, "equals", p + "/frontier.json", false);
    add("08 census with 20 rules", graph, {"step08"}, "token", "D4_REDUCED_RULE_CENSUS_PASS", false);
    add("09 triangle tables from seeds", graph, {"step09"}, "token", "D4_TRIANGLE_TABLES_FROM_SEEDS_PASS", false);
    add("10 free-part catalogue", graph, {"step10"}, "token", "D4_CATALOG_COMPLETE_INDEPENDENT_PASS", false);
    add("11 E=62 free-part covers", graph, {"step11", "--seed", "9"}, "equals", g + "/D4/freepart-verified.json", false);
    add("12 W286 covers and one-seven profile", graph, {"step12"}, "equals", g + "/D4/w286-cover.json", false);
    add("13 eleventh triangle table", graph, {"step13"}, "equals", g + "/D4/seed11.json", false);
    add("14 W286 free-part shapes and stars", graph, {"step14"}, "equals", g + "/D4/w286-shapes.json", false);
    add("15 W286 single free edge", graph, {"step15"}, "equals", g + "/D4/k2-exclusions.json", false);
    add("16 two disjoint free edges", graph, {"step16"}, "token", "SATURATED_2K2_EXCLUDED", false);
    add("17 W286 two-anchor bank", graph, {"step17"}, "token", "W286_TWO_ANCHOR_PROFILE_REPLAY_PASS", false);
    add("18 W280 and W281 profiles", graph, {"step18"}, "token", "D4_T12_REPLAY_PASS", false);
    add("19 W286 three-anchor bank", graph, {"step19"}, "token", "HIGHER_ANCHOR_REPLAY_PASS anchors=3 representatives=6141 controls=6", true);
    add("20 W286 four-anchor bank", graph, {"step20"}, "token", "HIGHER_ANCHOR_REPLAY_PASS anchors=4 representatives=5813 controls=6", true);
    add("21 triangle seeds by SAT", graph, {"step21"}, "token", "\"status\": \"D4_SEED_RECHECK_PASS\", \"claims\": 15", true);
    add("22 W287 profiles by SAT", graph, {"step22", "--work", out}, "token", "\"status\": \"D4_W287_REPLAY_PASS\"", true);
    add("23 earlier endpoint cross-check", graph, {"step23", "4"}, "token", "\"strict_ceiling\": \"0.628071157312504\"", false);
    add("24 native census enumeration", graph, {"step24"}, "token", "\"status\": \"D4_NATIVE_ENUMERATION_REPRODUCED\"", false);
    {
        std::vector<std::string> args = {"step25"};
        if (second_checker) args.push_back("--second-checker");
        add("25 census rule proofs", graph, args, "token", "\"status\": \"D4_CENSUS_RULE_PROOFS_PASS\"", true);
    }
    add("26 slack floors of prefix entry 22", slack, {"--base", base}, "token", "\"status\": \"D4_SLACK_FLOORS_PASS\"", true);
    add("27 exterior fraction and full-cell endpoint", join(CPP, "driver/bin/check_flag_exterior"), {}, "equals", "data/flag-endpoint.json", false);
    return v;
}

// One row per process. Step 21 becomes four rows whose claims partition its DEFAULT list.
std::vector<Row> plan(const std::string& out, int workers, int jobs, bool second_checker) {
    std::vector<Row> rows;
    for (Row row : steps(out, workers, second_checker)) {
        if (row.key == "21") {
            std::vector<std::string> claims;
            for (const auto& [k, group] : SEED_GROUPS) claims.insert(claims.end(), group.begin(), group.end());
            std::vector<std::string> shipped(d4g::DEFAULT_SEED_CLAIMS, d4g::DEFAULT_SEED_CLAIMS + 15);   // what step 21 runs by default
            std::vector<std::string> a = claims, b = shipped;
            std::sort(a.begin(), a.end());
            std::sort(b.begin(), b.end());
            std::set<std::string> unique(claims.begin(), claims.end());
            if (a != b || unique.size() != claims.size()) throw py::Exception("seed groups do not partition the default claim list of step 21");
            for (const auto& [sub, group] : SEED_GROUPS) {
                Row r = row;
                r.key = sub;
                r.name = sub + " " + row.name.substr(3) + " " + group[0] + (group.size() > 1 ? " ..." : "");
                r.args = {"step21"};
                r.args.insert(r.args.end(), group.begin(), group.end());
                r.check_kind = "token";
                r.check_value = "\"status\": \"D4_SEED_RECHECK_PASS\", \"claims\": " + std::to_string(group.size()) + "}";
                r.cores = 1;
                rows.push_back(r);
            }
            continue;
        }
        row.cores = std::min(jobs, row.key == "01" ? workers : row.key == "26" ? 3 : 1);
        row.needs = needs_of(row.key);
        rows.push_back(row);
    }
    return rows;
}

double now() { return util::now(); }

pid_t start_row(const Row& row, const std::string& out_file, const std::string& err_file) {
    std::vector<std::string> envs;
    static const char* const THREADS[] = {"OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"};
    for (char** e = environ; *e; ++e) {
        std::string s = *e, key = s.substr(0, s.find('='));
        bool skip = false;
        for (const char* t : THREADS) skip = skip || key == t;
        if (!skip) envs.push_back(s);
    }
    for (const char* t : THREADS) envs.push_back(std::string(t) + "=1");
    pid_t pid = fork();
    if (pid < 0) throw py::RuntimeError("fork failed");
    if (pid == 0) {
        if (chdir(PKG.c_str()) != 0) _exit(127);
        int in = open("/dev/null", O_RDONLY);
        int o = open(out_file.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
        int e = open(err_file.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
        if (in < 0 || o < 0 || e < 0) _exit(127);
        dup2(in, 0);
        dup2(o, 1);
        dup2(e, 2);
        for (int fd = 3; fd < 256; ++fd) close(fd);
        std::vector<char*> av, ev;
        av.push_back(const_cast<char*>(row.program.c_str()));
        for (const auto& a : row.args) av.push_back(const_cast<char*>(a.c_str()));
        av.push_back(nullptr);
        for (const auto& s : envs) ev.push_back(const_cast<char*>(s.c_str()));
        ev.push_back(nullptr);
        execve(row.program.c_str(), av.data(), ev.data());
        _exit(127);
    }
    return pid;
}

long py_round(double x) { return std::lround(std::nearbyint(x)); }   // Python round(): half to even

std::string seconds_text(double s) {
    char buf[64];
    std::snprintf(buf, sizeof buf, "%.0f", s);   // format(s, '.0f')
    return buf;
}

}  // namespace

int main(int argc, char** argv) {
    std::string out_arg;
    int jobs = 4, workers = 2;
    bool quick = false, second_checker = false;
    auto usage = [&](const std::string& msg) {
        std::cerr << "usage: d4_run_all --out NEW_EMPTY_FOLDER [--jobs N] [--workers W] [--quick] [--second-checker]\n"
                  << "d4_run_all: error: " << msg << "\n";
        return 2;
    };
    auto parse_int = [&](const std::string& s, int& v) {
        size_t used = 0;
        try {
            long x = std::stol(s, &used);
            if (used != s.size()) return false;
            v = (int)x;
            return true;
        } catch (...) {
            return false;
        }
    };
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i], value;
        bool has_value = false;
        size_t eq = a.find('=');
        if (a.compare(0, 2, "--") == 0 && eq != std::string::npos) {
            value = a.substr(eq + 1);
            a = a.substr(0, eq);
            has_value = true;
        }
        auto take = [&](std::string& dst) {
            if (!has_value) {
                if (i + 1 >= argc) return false;
                value = argv[++i];
            }
            dst = value;
            return true;
        };
        if (a == "--out") {
            if (!take(out_arg)) return usage("argument --out: expected one argument");
        } else if (a == "--jobs" || a == "--workers") {
            std::string v;
            int x = 0;
            if (!take(v)) return usage("argument " + a + ": expected one argument");
            if (!parse_int(v, x)) return usage("argument " + a + ": invalid int value: '" + v + "'");
            (a == "--jobs" ? jobs : workers) = x;
        } else if (a == "--quick") {
            quick = true;
        } else if (a == "--second-checker") {
            second_checker = true;
        } else {
            return usage("unrecognized arguments: " + a);
        }
    }
    if (out_arg.empty()) return usage("the following arguments are required: --out");
    try {
        std::string dir = util::self_exe_dir();
        while (!util::is_dir(join(dir, "verify/graph"))) {
            std::string up = util::parent(dir);
            if (up == dir) throw py::Exception("package root (a folder with verify/graph) not found above the binary");
            dir = up;
        }
        PKG = dir;
        CPP = join(PKG, "verify/cpp");
        std::string out = util::resolve(out_arg);
        if (util::exists(out) || out == PKG || out.compare(0, PKG.size() + 1, PKG + "/") == 0) {
            std::cerr << "OUT must be a new folder outside the package\n";
            return 1;
        }
        if (jobs < 1 || workers < 1) {
            std::cerr << "--jobs and --workers must be at least 1\n";
            return 1;
        }
        workers = std::min(workers, jobs);
        util::mkdirs(join(out, "logs"));
        std::vector<Row> rows = plan(out, workers, jobs, second_checker);
        std::map<std::string, std::string> results;
        double begin = now();
        for (Row& row : rows)
            if (row.is_long && quick) results[row.key] = "SKIPPED";
        auto gates = [&](const Row& row) {
            for (const Row& other : rows)
                if (std::find(other.needs.begin(), other.needs.end(), row.key) != other.needs.end()) return true;
            return false;
        };
        auto rank = [&](const Row& row) {   // steps that other steps wait for go first, then the longest remaining chain
            int after = 0;
            for (const Row& other : rows)
                if (std::find(other.needs.begin(), other.needs.end(), row.key) != other.needs.end()) after = std::max(after, estimate(other.key));
            return std::make_pair(!gates(row), -(estimate(row.key) + after));
        };
        std::vector<size_t> pending;
        for (size_t i = 0; i < rows.size(); ++i)
            if (!results.count(rows[i].key)) pending.push_back(i);
        std::stable_sort(pending.begin(), pending.end(), [&](size_t a, size_t b) { return rank(rows[a]) < rank(rows[b]); });
        std::vector<Running> running;
        auto finish = [&](Running& r, int status) {
            Row& row = rows[r.row];
            std::string stdout_text = util::read_file(r.out_file), stderr_text = util::read_file(r.err_file);
            util::remove_file(r.out_file);
            util::remove_file(r.err_file);
            int code = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
            bool ok = false;
            try {
                std::string log_name = row.name;
                for (char& c : log_name) {
                    if (c == ' ') c = '_';
                    else if (c == ',') c = '-';
                }
                std::string command = row.program;
                if (command.compare(0, CPP.size() + 1, CPP + "/") == 0) command = command.substr(PKG.size() + 1);
                for (const auto& a : row.args) command += " " + a;
                util::write_file(join(join(util::resolve(out_arg), "logs"), log_name + ".log"),
                                 "$ " + command + "\nexit " + std::to_string(code) + "\n--- stdout\n" + stdout_text + "--- stderr\n" + stderr_text);
                if (!valid_utf8(stdout_text) || !valid_utf8(stderr_text)) throw py::Exception("output is not UTF-8");
                ok = code == 0 && passed(row, stdout_text);
            } catch (const std::exception&) {   // any failure to run or judge a step is a failed step
                ok = false;
            }
            row.seconds = now() - r.start;
            results[row.key] = ok ? "PASS" : "FAIL";
            std::cout << results[row.key] << "  " << row.name << "  (" << seconds_text(row.seconds) << " s)" << std::endl;
        };
        while (!pending.empty() || !running.empty()) {
            // reap finished children
            for (size_t k = 0; k < running.size();) {
                int status = 0;
                pid_t w = waitpid(running[k].pid, &status, WNOHANG);
                if (w == running[k].pid) {
                    finish(running[k], status);
                    running.erase(running.begin() + k);
                } else {
                    ++k;
                }
            }
            int busy = 0;
            for (const Running& r : running) busy += rows[r.row].cores;
            int free_cores = jobs - busy;
            for (size_t pi = 0; pi < pending.size();) {
                Row& row = rows[pending[pi]];
                std::vector<std::string> state;
                bool any_bad = false, any_fail = false, all_pass = true;
                for (const std::string& key : row.needs) {
                    auto it = results.find(key);
                    std::string s = it == results.end() ? "" : it->second;
                    if (s == "FAIL" || s == "SKIPPED") any_bad = true;
                    if (s == "FAIL") any_fail = true;
                    if (s != "PASS") all_pass = false;
                }
                if (any_bad) {
                    // The input of this step is missing, so it cannot run. It never counts as passed.
                    results[row.key] = any_fail ? "FAIL" : "SKIPPED";
                    std::cout << results[row.key] << "  " << row.name << "  (not run: a step it needs did not pass)" << std::endl;
                    pending.erase(pending.begin() + pi);
                } else if (all_pass) {
                    if (row.cores <= free_cores) {
                        std::string tag = join(join(out, "logs"), ".run-" + row.key);
                        Running r{0, tag + ".out", tag + ".err", now(), pending[pi]};
                        if (!util::is_file(row.program)) {
                            // a missing program is a failed step, never a skipped one
                            row.seconds = 0;
                            util::write_file(join(join(out, "logs"), [&] {
                                std::string n = row.name;
                                for (char& c : n) c = c == ' ' ? '_' : c == ',' ? '-' : c;
                                return n;
                            }() + ".log"), "$ " + row.program + "\nexit 127\n--- stdout\n--- stderr\nprogram not found\n");
                            results[row.key] = "FAIL";
                            std::cout << "FAIL  " << row.name << "  (program not found: " << row.program << ")" << std::endl;
                            pending.erase(pending.begin() + pi);
                            continue;
                        }
                        r.pid = start_row(row, r.out_file, r.err_file);
                        running.push_back(r);
                        free_cores -= row.cores;
                        pending.erase(pending.begin() + pi);
                    } else if (gates(row)) {
                        break;   // keep the free cores for this step: one-core steps must not starve it
                    } else {
                        ++pi;
                    }
                } else {
                    ++pi;
                }
            }
            if (!pending.empty() || !running.empty()) usleep(200000);
        }
        for (const Row& row : rows)
            if (!results.count(row.key)) throw py::AssertionError("a row has no result");
        std::vector<std::string> failed, skipped;
        for (const Row& row : rows) {
            if (results[row.key] == "FAIL") failed.push_back(row.name);
            if (results[row.key] == "SKIPPED") skipped.push_back(row.name);
        }
        double wall_seconds = now() - begin;
        std::string status = failed.empty() && skipped.empty() ? "D4_PACKAGE_CHECK_PASS" : (!failed.empty() ? "D4_PACKAGE_CHECK_FAIL" : "D4_PACKAGE_QUICK_CHECK_PASS");
        js::Value summary = js::Value::object();
        summary.set("status", js::Value::str(status));
        summary.set("jobs", js::Value::integer(jobs));
        summary.set("wall_seconds", js::Value::integer(py_round(wall_seconds)));
        js::Value list = js::Value::array();
        for (const Row& row : rows) {
            js::Value item = js::Value::object();
            item.set("step", js::Value::str(row.name));
            item.set("result", js::Value::str(results[row.key]));
            item.set("seconds", js::Value::integer(py_round(row.seconds)));
            list.push(item);
        }
        summary.set("steps", list);
        if (!skipped.empty() && failed.empty()) summary.set("not_checked", js::Value::str(NOT_PROVED_BY_QUICK));
        util::write_file(join(out, "summary.json"), js::dump_indent2(summary) + "\n");
        std::string line = status;
        if (!failed.empty()) {
            line += ": failed [";
            for (size_t i = 0; i < failed.size(); ++i) line += (i ? ", " : "") + js::py_repr_str(failed[i]);
            line += "]";
        }
        if (!skipped.empty()) {
            std::set<std::string> prefixes;
            for (const std::string& n : skipped) prefixes.insert(n.substr(0, 2));
            line += "; skipped " + std::to_string(prefixes.size()) + " steps";
        }
        line += "; wall " + std::to_string(py_round(wall_seconds)) + " s with " + std::to_string(jobs) + " jobs";
        std::cout << line << std::endl;
        if (!skipped.empty() && failed.empty()) std::cout << NOT_PROVED_BY_QUICK << std::endl;
        return failed.empty() ? 0 : 1;
    } catch (const std::exception& e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
