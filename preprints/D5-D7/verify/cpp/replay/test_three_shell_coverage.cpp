// C++ port of verify/replay/test_three_shell_coverage_polycap_d5.py and _d6.py: isolated negative
// controls that detect omission of a radial segment (D), rectangle (P) or shell (T).
//   test_three_shell_coverage CANDIDATE --out OUT [--verifier PATH]
// The dimension comes from the candidate. VERIFIER only names the checker source recorded in OUT
// (default verify/cpp/D{n}/d{n}.cpp).
#include "../common/cli.hpp"
#include "dims_controls.hpp"

using js::Value;
using py::Q;
using py::require;

static std::string rejected(const std::function<void()>& call, const std::vector<std::string>& fragments) {
    try {
        call();
    } catch (const py::ValueError& exc) {
        std::string msg = exc.what();
        bool any = false;
        for (const auto& f : fragments) any = any || msg.find(f) != std::string::npos;
        require(any, "(" + fragments[0] + ", " + msg + ")");
        return msg;
    }
    throw py::AssertionError("missing rejection: " + fragments[0]);
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        std::string candidate, out, verifier;
        for (int i = 1; i < argc; i++) {
            std::string a = argv[i];
            if (a == "--out" && i + 1 < argc) out = argv[++i];
            else if (a == "--verifier" && i + 1 < argc) verifier = argv[++i];
            else if (candidate.empty()) candidate = a;
            else throw cli::SystemExit("usage: test_three_shell_coverage CANDIDATE --out OUT [--verifier PATH]", 2);
        }
        require(!candidate.empty() && !out.empty(), "usage");
        Value c = js::parse(util::read_file(candidate));
        long dim = c.at("dimension").as_i64();
        dimsc::Stage S = dimsc::stage(dim);
        S.init();
        if (verifier.empty()) verifier = util::join(cli::package_root(), "verify/cpp/D" + std::to_string(dim) + "/d" + std::to_string(dim) + ".cpp");
        require(c.at("shells").size() == 3 && c.at("rs").size() == 4);
        std::vector<Q> shells;
        for (const auto& x : c.at("shells").arr) shells.push_back(cli::fraction(x));
        py::Arb R2 = S.frac_to_arb(cli::fraction(c.at("R_sq")));
        py::Arb R = R2.sqrt();
        Q endpoint = cli::fraction(c.at("d_end_basis"));
        std::vector<long> rs;
        for (const auto& r : c.at("rs").arr) rs.push_back(r.as_i64());
        long n = 0;
        std::vector<long> offsets;
        for (long r : rs) { offsets.push_back(n); n += r; }
        Value controls = Value::array();
        for (long seg = 0; seg < 4; seg++) {
            std::vector<py::Matrix> As = {py::Matrix(n, std::vector<Q>(n, Q(0L)))};
            std::vector<Q> z(n, Q(0L));
            for (size_t j = 0; j < offsets.size(); j++) z[offsets[j]] = Q((long)j == seg ? 100L : -100L);
            std::string error = rejected([&] { S.condition_D(R, shells, endpoint, rs, As, z, {Q(0L), Q(0L), Q(0L)}); },
                                         {"Condition (D) FAILED on segment " + std::to_string(seg)});
            Value row = Value::object();
            row.set("stage", Value::str("D"));
            row.set("segment", Value::integer(seg));
            row.set("status", Value::str("EXPECTED_REJECTION"));
            row.set("error", Value::str(error));
            controls.push(row);
            std::cout << "[PASS] isolated D segment " << seg << std::endl;
        }
        for (long left = 0; left < 4; left++)
            for (long right = left; right < 4; right++) {
                py::Matrix A(n, std::vector<Q>(n, Q(0L)));
                for (size_t i = 0; i < offsets.size(); i++)
                    for (size_t j = 0; j < offsets.size(); j++) {
                        bool hit = ((long)i == left && (long)j == right) || ((long)i == right && (long)j == left);
                        A[offsets[i]][offsets[j]] = Q(hit ? 100L : -100L);
                    }
                std::string error = rejected([&] { S.condition_P(R, shells, endpoint, rs, 0, {A}, {py::Poly{Q(0L)}, py::Poly{Q(0L)}, py::Poly{Q(0L)}}); },
                                             {"Condition (P) FAILED on rect (" + std::to_string(left) + "," + std::to_string(right) + ")"});
                Value row = Value::object();
                row.set("stage", Value::str("P"));
                Value rect = Value::array();
                rect.push(Value::integer(left));
                rect.push(Value::integer(right));
                row.set("rect", rect);
                row.set("status", Value::str("EXPECTED_REJECTION"));
                row.set("error", Value::str(error));
                controls.push(row);
                std::cout << "[PASS] isolated P rectangle (" << left << "," << right << ")" << std::endl;
            }
        for (long target = 0; target < 3; target++) {
            std::vector<py::Block> Bs;
            for (long j = 0; j < 3; j++) {
                Q value = j < target ? Q(-100L) : j == target ? Q(1L) : Q(0L);
                Bs.push_back(py::Block{py::Matrix{{value}}});
            }
            std::vector<std::string> fragments;
            if (dim == 5)
                fragments = {"Condition (T_" + std::to_string(target) + ") FAILED",
                             "Condition (T_polynomial) FAILED: Polynomial nonpositivity rejected shell" + std::to_string(target) + ":"};
            else
                fragments = {"Condition (T_polynomial) FAILED"};
            std::string error = rejected([&] { S.condition_T(R, R2, shells, {0, 0, 0}, Bs); }, fragments);
            if (dim == 6) require(error.find("rejected shell" + std::to_string(target) + ":") != std::string::npos, "(" + std::to_string(target) + ", " + error + ")");
            Value row = Value::object();
            row.set("stage", Value::str("T"));
            row.set("shell", Value::integer(target));
            row.set("status", Value::str("EXPECTED_REJECTION"));
            row.set("error", Value::str(error));
            controls.push(row);
            std::cout << "[PASS] isolated T shell " << target << std::endl;
        }
        Value result = Value::object();
        result.set("status", Value::str("PASS"));
        result.set("scope", Value::str("stage-domain negative controls; full certificate suite remains required"));
        result.set("candidate", Value::str(util::resolve(candidate)));
        result.set("verifier", Value::str(util::resolve(verifier)));
        Value counts = Value::object();
        counts.set("D", Value::integer(4));
        counts.set("P", Value::integer(10));
        counts.set("T", Value::integer(3));
        result.set("counts", counts);
        result.set("controls", controls);
        util::write_file(out, js::dump_indent2(result) + "\n");
        std::cout << "ALL 17 THREE-SHELL DOMAIN NEGATIVE CONTROLS PASSED" << std::endl;
        return 0;
    });
}
