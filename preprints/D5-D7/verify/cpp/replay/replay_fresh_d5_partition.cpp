// C++ port of verify/replay/replay_fresh_D5_partition.py: the fresh D5 proof over the exact
// closed partition. Every component is proved afresh by worker processes on a shared queue, then
// the final audit, the stage consumer (PSD, D, P, objective, global passage, certificate controls),
// the global-passage regressions and the domain controls run, each as its own program.
//   replay_fresh_d5_partition run --out DIR [--jobs N] [--geometry PARTITION] [--pair-max-depth N]
//                                [--check-setup] [--resume]
//   replay_fresh_d5_partition _worker TDIR --lane L --lanes N
#include <unistd.h>

#include <cstdlib>

#include "../common/cli.hpp"
#include "canon5.hpp"

using js::Value;
using py::Q;
using py::require;

static std::string bin(const std::string& name) { return util::join(cli::bin_dir(), name); }

// run(command, log): the log's first line is the command as a JSON list, then the program output.
static void run_step(const std::vector<std::string>& command, const std::string& log) {
    Value list = Value::array();
    for (const auto& c : command) list.push(Value::str(c));
    util::write_file(log, js::dump(list) + "\n");
    int rc = util::run(command, log, true);
    require(rc == 0, "Proof gate failed; see " + log);
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("Do not run with Python -O (C++: built with NDEBUG)");
        if (argc < 2) throw cli::SystemExit("usage: replay_fresh_d5_partition run|_worker ...", 2);
        std::string action = argv[1];
        if (action == "_worker") {
            require(argc >= 7, "usage: _worker TDIR --lane L --lanes N");
            std::string tdir = argv[2];
            long lane = -1, lanes = -1;
            for (int i = 3; i + 1 < argc; i++) {
                if (std::string(argv[i]) == "--lane") lane = std::atol(argv[i + 1]);
                if (std::string(argv[i]) == "--lanes") lanes = std::atol(argv[i + 1]);
            }
            Value manifest = canon5::strict_json(util::join(tdir, "partition.json"));
            long n = manifest.at("dimension").as_i64();
            require(manifest.at("dimension").is_int() && (n == 5 || n == 6));
            require(n == 5, "For current D6 certificates use the monolithic replay commands.");
            d5::init_module();
            canon5::run_components(tdir, lane, lanes, util::join(tdir, "cache_equivalence.json"));
            return 0;
        }
        require(action == "run", "usage: replay_fresh_d5_partition run --out DIR ...");
        std::string package = cli::package_root();
        std::string geometry = util::join(package, "data/D5/partition.json"), out;
        long jobs = 2, pair_max_depth = 72;
        bool check_setup = false, resume = false;
        for (int i = 2; i < argc; i++) {
            std::string a = argv[i];
            auto next = [&]() -> std::string { require(i + 1 < argc, "missing value for " + a); return argv[++i]; };
            if (a == "--out") out = next();
            else if (a == "--jobs") jobs = std::atol(next().c_str());
            else if (a == "--geometry") geometry = next();
            else if (a == "--pair-max-depth") pair_max_depth = std::atol(next().c_str());
            else if (a == "--check-setup") check_setup = true;
            else if (a == "--resume") resume = true;
            else throw cli::SystemExit("unknown argument " + a, 2);
        }
        require(!out.empty(), "--out is required");
        d5::init_module();
        geometry = util::resolve(geometry);
        out = util::resolve(out);
        // fresh_manifest()
        std::vector<std::string> certs;
        for (const auto& name : util::list_dir(util::join(package, "data/D5")))
            if (name == "D5_BONF_R8_5_2BLK.json" || name == "D6_BONF_R8_5_2BLK.json") certs.push_back(util::join(package, "data/D5/" + name));
        require(certs.size() == 1);
        std::string cert = certs[0];
        Value data = canon5::strict_json(cert);
        long n = data.at("dimension").as_i64();
        require(data.at("dimension").is_int() && (n == 5 || n == 6));
        require(n == 5, "For current D6 certificates use the monolithic replay commands.");
        std::string verifier = canon5::verifier_path();
        canon5::Inputs in = canon5::parse_inputs(cert);
        require(js::equal(in.data, data));
        Value archived = canon5::strict_json(geometry);
        require(archived.at("dimension").as_i64() == n);
        Value leaves = Value::array();
        for (const auto& row : archived.at("components").arr) {
            Value leaf = Value::object();
            for (const char* k : {"index", "shell_index", "path", "root", "box"}) leaf.set(k, row.at(k));
            leaves.push(leaf);
        }
        std::vector<canon5::Box> roots;
        for (const auto& s : in.shells) roots.push_back(canon5::root_bounds(s));
        require(canon5::verify_cover(leaves, roots));
        Value guard = canon5::canonical_guard();
        Value manifest = Value::object();
        manifest.set("status", Value::str("EXACT_PARTITION_COVER_PROVED_T_NOT_YET_CHECKED"));
        manifest.set("certificate", Value::str(cert));
        manifest.set("certificate_sha256", Value::str(canon5::sha(cert)));
        manifest.set("verifier", Value::str(verifier));
        manifest.set("verifier_sha256", Value::str(canon5::sha(verifier)));
        manifest.set("worker_driver", Value::str(canon5::worker_driver_path()));
        manifest.set("worker_driver_sha256", Value::str(canon5::sha(canon5::worker_driver_path())));
        manifest.set("dimension", Value::integer(n));
        manifest.set("R_sq", Value::str(in.rho.str()));
        Value sh = Value::array();
        for (const auto& s : in.shells) sh.push(Value::str(s.str()));
        manifest.set("shells", sh);
        Value dg = Value::array();
        for (long d : in.degs) dg.push(Value::integer(d));
        manifest.set("degs", dg);
        Value depth_limits = Value::array();
        for (size_t j = 0; j < in.shells.size(); j++) {
            long m = -1;
            for (const auto& x : leaves.arr) if (x.at("shell_index").as_i64() == (long)j) m = std::max(m, (long)x.at("path").size());
            require(m >= 0, "max() arg is an empty sequence");
            depth_limits.push(Value::integer(m));
        }
        manifest.set("depth_limits", depth_limits);
        Value rv = Value::array();
        for (const auto& r : roots) { Value rr = Value::array(); for (const auto& x : r) rr.push(Value::str(x.str())); rv.push(rr); }
        manifest.set("roots", rv);
        manifest.set("coverage", Value::str("Every closed dyadic leaf included; exact union equals each enclosing root cube"));
        manifest.set("canonical_guard", guard);
        manifest.set("components", leaves);
        manifest.set("fresh_replay_geometry_source_sha256", Value::str(canon5::sha(geometry)));
        manifest.set("geometry_only_no_archived_signs_or_receipts_consumed", Value::boolean(true));
        std::string self = util::join(package, "verify/cpp/replay/replay_fresh_d5_partition.cpp");
        Value plan = Value::object();
        plan.set("status", Value::str("SETUP_ONLY_NO_NEW_DENSITY_PROOF"));
        plan.set("dimension", Value::integer(n));
        plan.set("package", Value::str(package));
        plan.set("certificate_sha256", Value::str(canon5::sha(cert)));
        plan.set("verifier_sha256", Value::str(canon5::sha(verifier)));
        plan.set("component_count", Value::integer((long)leaves.size()));
        plan.set("exact_cover_rechecked", Value::boolean(true));
        plan.set("all_B_blocks_exact_PSD", Value::boolean(true));
        plan.set("fresh_all_T_components_required", Value::boolean(true));
        plan.set("archived_numerical_signs_consumed", Value::boolean(false));
        plan.set("source_sha256", Value::str(canon5::sha(self)));
        if (check_setup) { std::cout << js::dump_indent2(plan) << std::endl; return 0; }
        require(jobs >= 1 && jobs <= 64);
        std::string tdir = util::join(out, "T");
        if (resume) require(util::is_dir(out) && js::equal(canon5::strict_json(util::join(tdir, "partition.json")), manifest));
        else {
            require(!util::exists(out));
            util::mkdirs(tdir);
            canon5::dump_atomic(util::join(tdir, "partition.json"), manifest);
        }
        double start = util::now();
        std::string test = util::join(tdir, "cache_equivalence.json");
        if (!util::exists(test)) canon5::cache_tests(test, in.rho);
        run_step({bin("audit_t_components5"), tdir}, util::join(out, "T_preflight.log"));
        std::string comps = util::join(tdir, "components");
        for (const auto& name : util::list_dir(comps))
            if (name.size() > 6 && name.substr(name.size() - 6) == ".claim") util::remove_file(util::join(comps, name));
        std::vector<int> workers;
        bool failed = false;
        for (long lane = 0; lane < jobs; lane++)
            workers.push_back(util::spawn({bin("replay_fresh_d5_partition"), "_worker", tdir, "--lane", std::to_string(lane), "--lanes", std::to_string(jobs)},
                                          util::join(out, "T_lane_" + std::to_string(lane) + ".log"), true));
        std::vector<int> codes(workers.size(), -1);
        while (true) {
            bool running = false;
            for (size_t i = 0; i < workers.size(); i++) {
                if (codes[i] >= 0) continue;
                codes[i] = util::poll(workers[i]);
                if (codes[i] < 0) running = true;
                else if (codes[i] != 0) failed = true;
            }
            if (failed) {
                for (size_t i = 0; i < workers.size(); i++) if (codes[i] < 0) { util::terminate(workers[i]); util::wait(workers[i]); }
                throw py::RuntimeError("Fresh T worker rejected; inspect T_lane logs");
            }
            if (!running) break;
            ::sleep(1);
        }
        canon5::aggregate(tdir);
        run_step({bin("audit_t_components5"), tdir, "--complete"}, util::join(out, "T_final_audit.log"));
        std::string proof = util::join(out, "complete");
        if (util::exists(proof)) {
            require(resume && util::is_file(util::join(proof, "COMPLETE.json")), "Remove incomplete complete/ before resuming");
            throw py::RuntimeError("Complete result already exists; select a new output for a fresh replay");
        }
        run_step({bin("verify_stages_transfer"), cert, verifier, "--out", proof, "--source-certificate", cert, "--source-T-lemma",
                  util::join(tdir, "CANONICAL_T_LEMMA.json"), "--global-checker", bin("check_d5_global_passage"), "--pair-max-depth",
                  std::to_string(pair_max_depth)},
                 util::join(out, "complete_proof.log"));
        std::string receipt = util::join(proof, "receipt.json");
        run_step({bin("test_d5_global_passage"), receipt}, util::join(out, "global_controls.log"));
        if (manifest.at("shells").size() == 3)
            run_step({bin("test_three_shell_coverage"), cert, "--verifier", verifier, "--out", util::join(out, "domain_controls.json")},
                     util::join(out, "domain_controls.log"));
        Value complete = canon5::strict_json(util::join(proof, "COMPLETE.json"));
        require(complete.at("status").s == "COMPLETE_FACTORED_PROOF_PASS");
        Value result = plan;
        result.set("status", Value::str("COMPLETE_FRESH_PARTITIONED_ALL_PACKINGS_PROOF_PASS"));
        result.set("claimed_density_bound", canon5::strict_json(cert).at("claimed_density_bound"));
        result.set("complete_sha256", Value::str(canon5::sha(util::join(proof, "COMPLETE.json"))));
        result.set("receipt_sha256", Value::str(canon5::sha(receipt)));
        result.set("global_sha256", Value::str(canon5::sha(util::join(proof, "global_passage.json"))));
        result.set("T_lemma_sha256", Value::str(canon5::sha(util::join(tdir, "CANONICAL_T_LEMMA.json"))));
        result.set("all_T_components_reproved_in_this_output_directory", Value::boolean(true));
        result.set("elapsed_seconds", Value::real(util::now() - start));
        canon5::dump_atomic(util::join(out, "FRESH_COMPLETE.json"), result);
        std::cout << js::dump_indent2(result) << std::endl;
        return 0;
    });
}
