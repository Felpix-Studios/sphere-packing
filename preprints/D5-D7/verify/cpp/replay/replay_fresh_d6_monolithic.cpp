// C++ port of verify/replay/replay_fresh_D6_monolithic.py: replay the D6 package from its exact certificate,
// using no old signs. Orchestration, not a new acceptance rule: the full monolithic T proof (beside the stage
// consumer's PSD, D and P), its exact-input polynomial audit, the strict all-stages consumer, the global
// passage controls and the three-shell domain controls, each as its own program.
//   replay_fresh_d6_monolithic --out DIR [--pair-max-depth N] [--check-setup] [--wait-for-T SECONDS]
// Programs called (all in this binary's folder): run_monolithic_t_d6, verify_stages_transfer + D6_SUFFIX,
// check_d6_global_passage, audit_polynomial_lemma_metadata_d6, check_d6_fresh_global_controls,
// test_three_shell_coverage + D6_SUFFIX. D6_SUFFIX is empty in the unified build (build.sh with
// D6/build.inc.sh: the shared programs serve both dimensions) and "_d6" in build_d6.sh, which builds
// its own copies of the shared programs. The kernel named in the records is verify/cpp/D6/d6.cpp.
#include <stdlib.h>
#include <unistd.h>

#include <iostream>
#include <map>
#include <set>

#include "../common/cli.hpp"
#include "canon6.hpp"
#include "stages.hpp"

using js::Value;
using py::require;

#ifndef D6_SUFFIX
#define D6_SUFFIX ""
#endif

static std::string bin(const std::string& name) { return util::join(cli::bin_dir(), name); }

// strict_json of the Python file: ValueError('duplicate key: ' + k), ValueError('nonfinite JSON: ' + v).
static Value strict_json(const std::string& path) {
    js::ParseOptions o;
    o.reject_duplicate_keys = true;
    o.reject_constants = true;
    o.duplicate_message = "duplicate key";
    o.constant_message = "nonfinite JSON";
    return js::parse(util::read_file(path), o);
}

static bool ends_with(const std::string& s, const std::string& suffix) { return s.size() >= suffix.size() && s.compare(s.size() - suffix.size(), suffix.size(), suffix) == 0; }

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("Do not use Python -O (C++: built with NDEBUG)");
        std::string out_arg;
        long pair_max_depth = 72, wait_for_T = 7200;
        bool check_setup = false;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            auto next = [&]() -> std::string { require(i + 1 < argc, "missing value for " + a); return argv[++i]; };
            if (a == "--out") out_arg = next();
            else if (a == "--pair-max-depth") pair_max_depth = std::atol(next().c_str());
            else if (a == "--wait-for-T") wait_for_T = std::atol(next().c_str());
            else if (a == "--check-setup") check_setup = true;
            else throw cli::SystemExit("unknown argument " + a, 2);
        }
        if (out_arg.empty()) throw cli::SystemExit("usage: replay_fresh_d6_monolithic --out DIR [--pair-max-depth N] [--check-setup] [--wait-for-T SECONDS]", 2);
        std::string package = cli::package_root();
        std::string out = util::resolve(out_arg);
        std::string verify = util::join(package, "verify/D6");
        std::string cert = util::join(package, "data/D6/D6_BONF_R8_5_2BLK.json");
        std::string kernel = canon6::verifier_path();
        Value data = strict_json(cert);
        require(data.at("dimension").is_int() && data.at("dimension").as_i64() == 6);
        canon6::Inputs parsed = canon6::parse_inputs(cert);
        require(js::equal(parsed.data, data) && parsed.shells.size() == 3);
        // The files whose bytes must not change during the replay: the certificate, the pinned polynomial core
        // in verify/D6 and the C++ checker sources.
        std::vector<std::string> dependencies = {cert};
        for (const auto& name : util::list_dir(verify)) {
            std::string p = util::join(verify, name);
            if (util::is_file(p) && ends_with(name, ".cpp")) dependencies.push_back(p);
        }
        std::string cppdir = util::join(package, "verify/cpp/D6");
        for (const auto& name : util::list_dir(cppdir)) {
            std::string p = util::join(cppdir, name);
            if (util::is_file(p) && (ends_with(name, ".cpp") || ends_with(name, ".hpp"))) dependencies.push_back(p);
        }
        std::map<std::string, std::string> hashes;
        for (const auto& p : dependencies) hashes[p.substr(package.size() + 1)] = stages::sha(p);
        std::string self = util::join(package, "verify/cpp/replay/replay_fresh_d6_monolithic.cpp");
        Value plan = Value::object();
        plan.set("status", Value::str("SETUP_ONLY_NO_NEW_DENSITY_PROOF"));
        plan.set("dimension", Value::integer(6));
        plan.set("package", Value::str(package));
        plan.set("certificate_sha256", Value::str(stages::sha(cert)));
        plan.set("verifier_sha256", Value::str(stages::sha(kernel)));
        plan.set("all_B_blocks_exact_PSD", Value::boolean(true));
        plan.set("fresh_all_T_required", Value::boolean(true));
        plan.set("archived_numerical_signs_consumed", Value::boolean(false));
        plan.set("source_sha256", Value::str(stages::sha(self)));
        if (check_setup) {
            std::cout << js::dump_indent2(plan) << std::endl;
            return 0;
        }
        require(!util::exists(out), "Choose a new output directory for a fresh replay");
        util::mkdirs(out);
        double started = util::now();
        auto run = [&](const std::string& label, const std::vector<std::string>& args) {
            std::cout << "START " << label << std::endl;
            int rc = util::run(args, util::join(out, label + ".log"));
            require(rc == 0, label + " failed; inspect " + util::join(out, label + ".log"));
            std::cout << "PASS " << label << std::endl;
        };
        std::string lemma = util::join(out, "fresh_T.json"), metadata = util::join(out, "polynomial_input_audit.json"), complete = util::join(out, "complete");
        // The T-only run and the PSD/D/P run are separate processes with no shared input but the certificate,
        // so they run at the same time. The stage consumer validates the T lemma when its driver reaches T.
        std::vector<std::pair<std::string, std::vector<std::string>>> jobs = {
            {"full_T", {bin("run_monolithic_t_d6"), cert, kernel, "--out", lemma}},
            {"full_proof", {bin(std::string("verify_stages_transfer") + D6_SUFFIX), cert, kernel, "--source-certificate", cert, "--source-T-lemma", lemma, "--wait-for-T-lemma",
                            std::to_string(wait_for_T), "--global-checker", bin("check_d6_global_passage"), "--pair-max-depth", std::to_string(pair_max_depth),
                            "--out", complete}}};
        std::vector<int> pids;
        for (const auto& [label, args] : jobs) {
            std::cout << "START " << label << std::endl;
            pids.push_back(util::spawn(args, util::join(out, label + ".log")));
        }
        std::vector<int> codes(pids.size(), -1);
        bool failure = false;
        auto cleanup = [&]() {
            for (size_t i = 0; i < pids.size(); i++)
                if (codes[i] < 0) {
                    util::terminate(pids[i]);
                    util::wait(pids[i]);
                }
        };
        try {
            while (true) {
                bool running = false;
                for (size_t i = 0; i < pids.size(); i++) {
                    if (codes[i] < 0) codes[i] = util::poll(pids[i]);
                    if (codes[i] < 0) running = true;
                    else if (codes[i] != 0) failure = true;
                }
                require(!failure, "full_T or full_proof failed; inspect its log");
                if (!running) break;
                ::sleep(1);
            }
        } catch (...) {
            cleanup();
            throw;
        }
        for (const auto& j : jobs) std::cout << "PASS " << j.first << std::endl;
        run("polynomial_metadata", {bin("audit_polynomial_lemma_metadata_d6"), cert, kernel, lemma, "--out", metadata});
        Value audit = strict_json(metadata);
        require(audit.at("status").s == "INDEPENDENT_POLYNOMIAL_LEMMA_INPUT_BINDING_PASS");
        require(audit.at("complete_T_present").is_bool() && audit.at("complete_T_present").b);
        {
            std::set<std::string> distinct;
            for (const auto& c : audit.at("negative_controls").arr) distinct.insert(c.s);
            require(distinct.size() == 8);
        }
        run("global_controls", {bin("check_d6_fresh_global_controls"), package, util::join(complete, "receipt.json"), "--out", util::join(out, "global_controls.json")});
        run("domain_controls", {bin(std::string("test_three_shell_coverage") + D6_SUFFIX), cert, "--verifier", kernel, "--out", util::join(out, "domain_controls.json")});
        require(strict_json(util::join(complete, "COMPLETE.json")).at("status").s == "COMPLETE_FACTORED_PROOF_PASS");
        require(strict_json(util::join(out, "global_controls.json")).at("status").s == "PASS");
        require(strict_json(util::join(out, "domain_controls.json")).at("status").s == "PASS");
        for (const auto& [path, value] : hashes) require(stages::sha(util::join(package, path)) == value);
        Value result = plan;
        result.set("status", Value::str("COMPLETE_FRESH_MONOLITHIC_ALL_PACKINGS_PROOF_PASS"));
        result.set("claimed_density_bound", data.at("claimed_density_bound"));
        result.set("complete_sha256", Value::str(stages::sha(util::join(complete, "COMPLETE.json"))));
        result.set("receipt_sha256", Value::str(stages::sha(util::join(complete, "receipt.json"))));
        result.set("global_sha256", Value::str(stages::sha(util::join(complete, "global_passage.json"))));
        result.set("T_lemma_sha256", Value::str(stages::sha(lemma)));
        result.set("T_boxes", audit.at("T_boxes"));
        result.set("polynomial_boxes", audit.at("polynomial_boxes"));
        result.set("polynomial_metadata_sha256", Value::str(stages::sha(metadata)));
        result.set("global_controls_sha256", Value::str(stages::sha(util::join(out, "global_controls.json"))));
        result.set("domain_controls_sha256", Value::str(stages::sha(util::join(out, "domain_controls.json"))));
        result.set("package_inputs_unchanged", Value::boolean(true));
        result.set("all_T_reproved_in_this_output_directory", Value::boolean(true));
        result.set("elapsed_seconds", Value::real(util::now() - started));
        util::write_file(util::join(out, "FRESH_COMPLETE.json"), js::dump_indent2(result) + "\n");
        std::cout << js::dump_indent2(result) << std::endl;
        return 0;
    });
}
