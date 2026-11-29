// C++ port of the main() of verify/replay/audit_polynomial_lemma_metadata.py for dimension 6: rebind a
// completed polynomial lemma to the exact canonical inputs and root arrays, then require that eight
// mutations of the record are rejected. (exact_identity and audit are in replay/polymeta.cpp.)
//   audit_polynomial_lemma_metadata_d6 CERT VERIFIER RECEIPT --out OUT
// The Python checks the SHA-256 of the lemma helper polynomial_nonpositivity.py and of polynomial_core.cpp
// next to the verifier. In C++ the helper is common/polylemma.cpp (its hash is the one embedded at build
// time) and the pinned core stays verify/D6/polynomial_core.cpp.
#include <iostream>

#include "../D6/d6.hpp"
#include "../common/cli.hpp"
#include "../common/polylemma.hpp"
#include "../common/pyfloat.hpp"
#include "canon6.hpp"
#include "polymeta.hpp"
#include "stages.hpp"

using js::Value;
using py::Q;
using py::require;

static void expect_rejected(const std::function<void()>& call, const std::string& label) {
    try {
        call();
    } catch (const py::AssertionError&) {
        return;
    }
    throw py::AssertionError("Mutation was accepted: " + label);
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build()) throw cli::SystemExit("C++: built with NDEBUG");
        std::vector<std::string> positional;
        std::string out;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--out" && i + 1 < argc) out = argv[++i];
            else positional.push_back(a);
        }
        if (positional.size() != 3 || out.empty()) throw cli::SystemExit("usage: audit_polynomial_lemma_metadata_d6 CERT VERIFIER RECEIPT --out OUT", 2);
        const std::string &certificate = positional[0], &verifier = positional[1], &receipt_path = positional[2];
        double started = util::now();
        Value raw = js::parse(util::read_file(certificate));
        long dimension = raw.at("dimension").as_i64();
        require(dimension == 6, "audit_polynomial_lemma_metadata_d6 is the dimension 6 program");
        canon6::Inputs in = canon6::parse_inputs(certificate);
        const Value& data = in.data;
        Value receipt = js::parse(util::read_file(receipt_path));
        Value lemma, T;
        bool full_T;
        if (receipt.at("status").is_str() && receipt.at("status").s == "CANONICAL_T_ONLY_PASS") {
            require(receipt.at("certificate_sha256").s == stages::sha(certificate));
            require(receipt.at("canonical_verifier_sha256").s == stages::sha(verifier));
            T = receipt.at("checks").at("condition_T");
            stages::validate_T_stage(T, data);
            lemma = T.at("polynomial_nonpositivity_lemma");
            full_T = true;
        } else {
            require(receipt.at("status").s == "COMPLETE_CPP_POLYNOMIAL_LEMMA_PASS_NOT_FULL_T");
            require(receipt.at("certificate_sha256").s == stages::sha(certificate));
            lemma = receipt.at("lemma");
            full_T = false;
        }
        require(polylemma::helper_sha256_on_disk() == std::string(polylemma::helper_sha256_pinned()));
        require(stages::sha(polylemma::core_path(6)) == std::string(polylemma::EXPECTED_CORE));
        polylemma::Namespace V = d6::lemma_namespace();
        require(polymeta::audit(data, V, in.shells, in.degs, in.Bs, lemma));
        Value controls = Value::array();
        struct Mutation { const char* label; std::function<void(Value&)> mutate; };
        std::vector<Mutation> mutations = {
            {"changed_exact_input_hash", [](Value& x) { x.set("exact_polynomial_input_sha256", Value::str(std::string(64, '0'))); }},
            {"active_geometry_claim", [](Value& x) { x.at("shells").at(0L).set("active_geometry_checks", Value::integer(1)); }},
            {"positive_polynomial_upper_bound", [](Value& x) { x.at("shells").at(0L).set("maximum_polynomial_upper_bound", Value::real(1e-15)); }},
            {"missing_shell", [](Value& x) { x.at("shells").arr.pop_back(); }},
            {"changed_root_coefficients", [](Value& x) { x.at("shells").at(0L).set("root_B_bytes_sha256", Value::str(std::string(64, '0'))); }},
            {"changed_root_error", [](Value& x) { x.at("shells").at(0L).set("root_error_binary64", Value::str(py::float_hex(1.0))); }},
            {"unsafe_compiler_flags", [](Value& x) { x.at("compile_and_environment").at("compiler_arguments").push(Value::str("-ffast-math")); }},
        };
        for (auto& m : mutations) {
            Value bad = lemma;
            m.mutate(bad);
            expect_rejected([&] { polymeta::audit(data, V, in.shells, in.degs, in.Bs, bad); }, m.label);
            controls.push(Value::str(m.label));
        }
        Value changed = data;
        {
            Value& b = changed.at("Bs").at(-1L).at(0L).at(0L).at(0L);
            b = Value::str((cli::fraction(b) + Q(1L)).str());
        }
        require(polymeta::exact_identity(changed) != polymeta::exact_identity(data));
        controls.push(Value::str("changed_exact_B_identity"));
        Value result = Value::object();
        result.set("status", Value::str("INDEPENDENT_POLYNOMIAL_LEMMA_INPUT_BINDING_PASS"));
        result.set("dimension", Value::integer(dimension));
        result.set("certificate_sha256", Value::str(stages::sha(certificate)));
        result.set("verifier_sha256", Value::str(stages::sha(verifier)));
        result.set("receipt_sha256", Value::str(stages::sha(receipt_path)));
        result.set("exact_polynomial_input_sha256", Value::str(polymeta::exact_identity(data)));
        result.set("root_arrays_and_errors_recomputed", Value::boolean(true));
        result.set("polynomial_boxes", lemma.at("total_boxes"));
        result.set("complete_T_present", Value::boolean(full_T));
        result.set("T_boxes", full_T ? T.at("total_boxes") : Value());
        result.set("negative_controls", controls);
        result.set("source_sha256", Value::str(stages::sha(canon6::driver_path().substr(0, canon6::driver_path().rfind('/')) + "/audit_polynomial_lemma_metadata_d6.cpp")));
        result.set("elapsed_seconds", Value::real(util::now() - started));
        result.set("scope", Value::str("Binding and root-input replay for an observed complete proof; no new density claim by this audit alone"));
        util::write_file(util::resolve(out), js::dump_indent2(result) + "\n");
        std::cout << js::dump_indent2(result) << std::endl;
        return 0;
    });
}
