// verify_stages_transfer: C++ port of verify/replay/verify_stages_transfer.py, T-lemma mode (the
// mode both drivers use): fresh canonical PSD, D, P and objective; the T stage is transferred from a
// complete T-only lemma whose inputs must be exactly identical; then the global passage and the
// certificate negative controls run as separate programs.
//   verify_stages_transfer CERT VERIFIER --out DIR --source-certificate CERT --source-T-lemma LEMMA
//       --global-checker PROGRAM [--wait-for-T-lemma SECONDS] [--pair-max-depth N]
// VERIFIER is the C++ checker source whose SHA-256 the T lemma names (verify/cpp/D{n}/d{n}.cpp).
// Not ported: the full-source mode (--source-receipt/--source-global), which no driver uses.
#include <unistd.h>

#include <cstdlib>

#include "../D5/d5.hpp"
#include "../common/cli.hpp"
#include "../common/pyfloat.hpp"
#include "dims.hpp"
#include "stages.hpp"

using js::Value;
using py::Q;
using py::require;

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("run without -O (C++: built with NDEBUG)");
        std::string certificate, verifier, out, source_certificate, source_T_lemma, global_checker;
        long wait_for_T = 0, pair_max_depth = 60;
        std::vector<std::string> positional;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            auto next = [&]() -> std::string { require(i + 1 < argc, "missing value for " + a); return argv[++i]; };
            if (a == "--out") out = next();
            else if (a == "--source-certificate") source_certificate = next();
            else if (a == "--source-T-lemma") source_T_lemma = next();
            else if (a == "--global-checker") global_checker = next();
            else if (a == "--wait-for-T-lemma") wait_for_T = std::atol(next().c_str());
            else if (a == "--pair-max-depth") pair_max_depth = std::atol(next().c_str());
            else if (a == "--source-receipt" || a == "--source-global" || a == "--source-global-checker")
                throw cli::SystemExit("full-source mode is not ported (no driver uses it)", 2);
            else positional.push_back(a);
        }
        require(positional.size() == 2 && !out.empty(), "usage: verify_stages_transfer CERT VERIFIER --out DIR ...");
        certificate = util::resolve(positional[0]);
        verifier = util::resolve(positional[1]);
        out = util::resolve(out);
        util::mkdir_new(out);
        Value data = js::parse(util::read_file(certificate));
        long n = data.at("dimension").is_int() ? data.at("dimension").as_i64() : 0;
        require(n == 5 || n == 6);
        require(!source_T_lemma.empty() && !source_certificate.empty(), "T-lemma mode needs --source-certificate and --source-T-lemma");
        dims::Ops ops = dims::ops(n);
        ops.init();
        Value pair_extension;
        bool extended = pair_max_depth != 60;
        if (extended) {
            require(pair_max_depth >= 60 && pair_max_depth <= 96);
            pair_extension = Value::object();
            pair_extension.set("method", Value::str("UNCHANGED_OUTWARD_P_PREDICATES_WITH_LARGER_FAILURE_DEPTH"));
            pair_extension.set("old_failure_depth", Value::integer(60));
            pair_extension.set("new_failure_depth", Value::integer(pair_max_depth));
            pair_extension.set("canonical_source_sha256", Value::str(util::sha256_file(verifier)));
            pair_extension.set("extension", Value::str("verify_condition_P parameter pair_max_depth (C++); replaces the Python AST edit of the literal 60"));
            pair_extension.set("only_changed_predicate_controls_a_raise", Value::boolean(true));
            pair_extension.set("acceptance_arithmetic_and_domains_unchanged", Value::boolean(true));
        }
        source_certificate = util::resolve(source_certificate);
        source_T_lemma = util::resolve(source_T_lemma);
        bool deferred = wait_for_T > 0;
        Value source, old_receipt, dependency;
        bool loaded = false;
        auto load_T_lemma = [&]() {
            auto [src, lemma] = stages::validate_T_lemma(source_certificate, source_T_lemma, data, verifier, n, ops.root_upper);
            source = src;
            old_receipt = Value::object();
            old_receipt.set("checks", lemma.at("checks"));
            dependency = Value::object();
            dependency.set("kind", Value::str("completed canonical T-only lemma with exact domain coverage"));
            dependency.set("source_T_lemma", Value::str(source_T_lemma));
            dependency.set("source_T_lemma_sha256", Value::str(util::sha256_file(source_T_lemma)));
            dependency.set("source_T_input_sha256", lemma.at("T_input_sha256"));
            dependency.set("source_T_seconds", lemma.at("elapsed_s"));
            dependency.set("canonical_verifier_sha256", lemma.at("canonical_verifier_sha256"));
            loaded = true;
        };
        if (!deferred) load_T_lemma();
        Value captured = Value::object();
        dims::StageHooks hooks;
        hooks.pair_max_depth = (int)pair_max_depth;
        hooks.captured = [&](const std::string& name, const Value& v) { captured.set(name, v); };
        hooks.condition_T = [&](const std::vector<Q>& shells, const std::vector<long>& degs, const std::vector<py::Block>& Bs) -> Value {
            // assert shells == list(map(Q, data['shells'])) and degs == data['degs']; assert Bs == exact_tree(data['Bs'])
            std::vector<Q> want;
            for (const auto& x : data.at("shells").arr) want.push_back(cli::fraction(x));
            require(shells == want);
            require(degs.size() == data.at("degs").size());
            for (size_t i = 0; i < degs.size(); i++) require(js::equal(data.at("degs").at((long)i), Value::integer(degs[i])));
            const Value& raw = data.at("Bs");
            require(raw.size() == Bs.size());
            for (size_t j = 0; j < Bs.size(); j++) {
                require(raw.at((long)j).size() == Bs[j].size());
                for (size_t k = 0; k < Bs[j].size(); k++) {
                    require(raw.at((long)j).at((long)k).size() == Bs[j][k].size());
                    for (size_t r = 0; r < Bs[j][k].size(); r++) {
                        const Value& rr = raw.at((long)j).at((long)k).at((long)r);
                        require(rr.size() == Bs[j][k][r].size());
                        for (size_t c = 0; c < Bs[j][k][r].size(); c++) {
                            const Value& x = rr.at((long)c);
                            if (!(x.is_int() || x.is_str())) throw py::ValueError("T inputs must use exact integer/rational values");
                            require(cli::fraction(x) == Bs[j][k][r][c]);
                        }
                    }
                }
            }
            if (deferred && !loaded) {
                double deadline = util::now() + (double)wait_for_T;
                while (!util::is_file(source_T_lemma)) {
                    require(util::now() < deadline, "T lemma did not appear in time");
                    ::sleep(1);
                }
                load_T_lemma();
            }
            if (!loaded) throw py::RuntimeError("PARTIAL ONLY: no complete T proof supplied");
            return old_receipt.at("checks").at("condition_T");
        };
        double started = util::now();
        Value receipt = ops.verify_certificate(certificate, hooks);
        require(loaded && !global_checker.empty());
        receipt.set("proof_mode", Value::str("FRESH_PSD_D_P_AND_EXACT_T_INPUT_IDENTITY"));
        if (extended) receipt.set("pair_traversal_extension", pair_extension);
        Value dep = dependency;
        dep.set("source_certificate", Value::str(source_certificate));
        dep.set("source_certificate_sha256", Value::str(util::sha256_file(source_certificate)));
        dep.set("T_boxes_are_inherited_from_source", Value::boolean(true));
        dep.set("identity_negative_controls_passed", Value::integer(stages::identity_controls(source, data)));
        receipt.set("T_proof_dependency", dep);
        std::string rp = util::join(out, "receipt.json");
        util::write_file(rp, js::dump_indent2(receipt) + "\n");
        std::string gp = util::join(out, "global_passage.json");
        std::vector<std::string> command = n == 5 ? std::vector<std::string>{global_checker, rp, certificate, "--out", gp}
                                                  : std::vector<std::string>{global_checker, rp, gp, certificate};
        require(util::run(command, util::join(out, "global.log")) == 0, "global passage failed");
        Value glob = js::parse(util::read_file(gp));
        require(glob.at("status").s == "PASS");
        if (n == 6) require(glob.at("certificate_sha256").s == util::sha256_file(certificate) && glob.at("receipt_sha256").s == util::sha256_file(rp));
        std::string test = util::join(cli::bin_dir(), n == 5 ? "test_d5_bonferroni" : "test_d6_bonferroni");
        require(util::run({test, certificate}, util::join(out, "certificate_controls.log")) == 0, "certificate negative controls failed");
        Value result = Value::object();
        result.set("status", Value::str("COMPLETE_FACTORED_PROOF_PASS"));
        result.set("dimension", Value::integer(n));
        result.set("certificate_sha256", Value::str(util::sha256_file(certificate)));
        result.set("receipt_sha256", Value::str(util::sha256_file(rp)));
        result.set("global_sha256", Value::str(util::sha256_file(gp)));
        result.set("source_T_fully_verified", Value::boolean(true));
        result.set("source_T_evidence_kind", dependency.at("kind"));
        Value fresh = Value::array();
        for (const char* s : {"schema", "PSD", "D", "P", "objective", "global passage", "certificate controls"}) fresh.push(Value::str(s));
        result.set("fresh_stages", fresh);
        result.set("transferred_stage", Value::str("T, with every input exactly identical"));
        result.set("claimed_density_bound", data.at("claimed_density_bound"));
        result.set("identity_negative_controls_passed", Value::integer(5));
        result.set("elapsed_seconds", Value::real(util::now() - started));
        if (extended) result.set("pair_traversal_extension", pair_extension);
        util::write_file(util::join(out, "COMPLETE.json"), js::dump_indent2(result) + "\n");
        std::cout << js::dump_indent2(result) << std::endl;
        return 0;
    });
}
