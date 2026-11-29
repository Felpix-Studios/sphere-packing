// C++ port of verify/replay/run_monolithic_T.py: fresh, complete canonical T traversal for D6; no
// density claim by this stage alone.
//   run_monolithic_t_d6 CERT VERIFIER --out OUT
// VERIFIER is the C++ checker source (verify/cpp/D6/d6.cpp) whose SHA-256 the record names.
#include <iostream>

#include "../common/cli.hpp"
#include "canon6.hpp"
#include "stages.hpp"

using js::Value;
using py::require;

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("Do not run with Python -O (C++: built with NDEBUG)");
        std::vector<std::string> positional;
        std::string out;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--out" && i + 1 < argc) out = argv[++i];
            else positional.push_back(a);
        }
        if (positional.size() != 2 || out.empty()) throw cli::SystemExit("usage: run_monolithic_t_d6 CERT VERIFIER --out OUT", 2);
        std::string certificate = positional[0], verifier = positional[1];
        Value data = js::parse(util::read_file(certificate));
        require(data.at("dimension").as_i64() == 6);
        canon6::Inputs in = canon6::parse_inputs(certificate);
        std::string certificate_hash = stages::sha(certificate), verifier_hash = stages::sha(verifier);
        double start = util::now();
        Value ev = Value::object();
        ev.set("event", Value::str("START_FRESH_MONOLITHIC_T"));
        ev.set("certificate", Value::str(util::resolve(certificate)));
        ev.set("certificate_sha256", Value::str(certificate_hash));
        ev.set("verifier_sha256", Value::str(verifier_hash));
        std::cout << js::dump(ev) << std::endl;
        py::Arb R2 = d6::frac_to_arb(in.rho);
        Value result = d6::verify_condition_T(R2.sqrt(), R2, in.shells, in.degs, in.Bs);
        stages::validate_T_stage(result, data);
        require(stages::sha(certificate) == certificate_hash && stages::sha(verifier) == verifier_hash);
        Value inputs = stages::normalized_T(data);
        js::DumpOptions compact;
        compact.sort_keys = true;
        compact.compact = true;
        Value receipt = Value::object();
        receipt.set("status", Value::str("CANONICAL_T_ONLY_PASS"));
        receipt.set("scope", Value::str("Fresh complete T traversal; no density claim"));
        receipt.set("certificate", Value::str(util::resolve(certificate)));
        receipt.set("certificate_sha256", Value::str(certificate_hash));
        receipt.set("canonical_verifier", Value::str(util::resolve(verifier)));
        receipt.set("canonical_verifier_sha256", Value::str(verifier_hash));
        receipt.set("T_inputs", inputs);
        receipt.set("T_input_sha256", Value::str(util::sha256_hex(js::dump(inputs, compact))));
        Value checks = Value::object();
        checks.set("condition_T", result);
        receipt.set("checks", checks);
        double elapsed = util::now() - start;
        receipt.set("elapsed_s", Value::real(elapsed));
        receipt.set("driver_sha256", Value::str(stages::sha(canon6::driver_path().substr(0, canon6::driver_path().rfind('/')) + "/run_monolithic_t_d6.cpp")));
        std::string path = util::resolve(out);
        util::mkdirs(util::parent(path));
        js::DumpOptions o;
        o.indent = 2;
        o.allow_nan = false;
        util::write_atomic(path, js::dump(receipt, o) + "\n");
        Value line = Value::object();
        line.set("status", receipt.at("status"));
        line.set("out", Value::str(out));
        line.set("total_boxes", result.at("total_boxes"));
        line.set("elapsed_s", Value::real(elapsed));
        std::cout << js::dump(line) << std::endl;
        return 0;
    });
}
