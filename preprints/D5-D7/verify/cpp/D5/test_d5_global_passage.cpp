// C++ port of verify/D5/test_d5_global_passage.py: tampered receipts must be rejected by
// check_d5_global_passage with the expected message, and no output file may appear.
//   test_d5_global_passage VERIFIED_RECEIPT
// The Python test runs the checker under python -O; here the -O case runs
// check_d5_global_passage_ndebug, the same source built with NDEBUG, which must refuse.
#include <stdlib.h>
#include <unistd.h>

#include <cmath>
#include <functional>

#include "../common/cli.hpp"

using js::Value;
using py::require;

struct Run { int code; std::string output; };

static Run run_global(const std::string& exe, const std::string& receipt, const std::string& out, const std::string& cert) {
    Run r;
    r.code = util::run_capture({util::join(cli::bin_dir(), exe), receipt, cert, "--out", out}, r.output);
    return r;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (cli::optimized_build() || argc != 2) throw cli::SystemExit("usage: test_d5_global_passage VERIFIED_RECEIPT (without -O)");
        Value receipt = js::parse_bytes(util::read_file(argv[1]));  // json.loads(read_bytes())
        std::string cert = util::join(cli::package_root(), "data/D5/D5_BONF_R8_5_2BLK.json");
        std::string temp = util::make_temp_dir("d5-global-passage-");
        auto P = [&](const std::string& n) { return util::join(temp, n); };
        std::string receipt_path = P("receipt.json");
        util::write_file(receipt_path, js::dump_indent2(receipt) + "\n");
        Run result = run_global("check_d5_global_passage", receipt_path, P("global_passage.json"), cert);
        require(result.code == 0, result.output);
        require(js::parse_bytes(util::read_file(P("global_passage.json"))).at("status").s == "PASS");
        std::cout << "[PASS] external receipt/output directories" << std::endl;

        Run optimized = run_global("check_d5_global_passage_ndebug", receipt_path, P("optimized.json"), cert);
        require(optimized.code != 0 && optimized.output.find("without -O") != std::string::npos, "NDEBUG build must refuse");
        require(!util::exists(P("optimized.json")));
        std::string alternate = P("D5_BONF_R8_5_2BLK.json");
        util::write_file(alternate, util::read_file(cert));
        Run substituted = run_global("check_d5_global_passage", receipt_path, P("alternate.json"), alternate);
        require(substituted.code != 0 && substituted.output.find("bundled package certificate") != std::string::npos);
        require(!util::exists(P("alternate.json")));

        auto list = [](std::initializer_list<Value> xs) { Value a = Value::array(); for (const auto& x : xs) a.push(x); return a; };
        struct Case { std::string field; Value bad; std::string text; };
        std::vector<Case> cases = {
            {"exact_U5_bound", Value::str("1"), "exact_U5_bound"},
            {"claimed_density_bound", Value::str("1/2"), "claimed_density_bound"},
            {"dimension", Value::real(5.0), "dimension"},
            {"R_sq", Value::str("3/2"), "R_sq"},
            {"shells", Value::array(), "shells"},
            {"d_end_basis", Value::str("5/2"), "d_end_basis"},
            {"degs", list({Value::integer(10), Value::real(6.0)}), "degs"},
            {"D", Value::real(14.0), "Receipt D"},
            {"rs", list({Value::integer(4), Value::integer(3), Value::integer(2)}), "rs"},
            {"certificate_sha256", Value::str(std::string(64, '0')), "certificate bytes"},
            {"verifier_version", Value::str("d5-certification-repair-v1"), "Wrong verifier version"},
            {"verifier_version", Value::str("d5-exact-domains-v2"), "Wrong verifier version"},
            {"checks", Value::object(), "Stage ldlt_psd"},
        };
        for (const auto& c : cases) {
            Value tampered = receipt;
            tampered.set(c.field, c.bad);
            std::string tp = P("tampered_" + c.field + ".json");
            util::write_file(tp, js::dump_indent2(tampered) + "\n");
            std::string out = P("tampered_" + c.field + ".out.json");
            Run r = run_global("check_d5_global_passage", tp, out, cert);
            require(r.code != 0, "Tampered " + c.field + " receipt unexpectedly passed:\n" + r.output);
            require(r.output.find(c.text) != std::string::npos, "expected text " + c.text + " in: " + r.output);
            require(!util::exists(out));
            std::cout << "[PASS] tampered " << c.field << " receipt rejected" << std::endl;
        }
        struct RowCase { std::vector<Value> path; Value value; std::string text; };
        auto K = [](const char* s) { return Value::str(s); };
        auto I = [](long i) { return Value::integer(i); };
        std::vector<RowCase> rows = {
            {{K("condition_P"), K("rects"), I(0), K("rect"), I(0)}, Value::boolean(false), "rectangle indices"},
            {{K("condition_T"), K("shells"), I(0), K("shell_index")}, Value::real(0.0), "shell index"},
            {{K("condition_T"), K("shells"), I(0), K("umax")}, Value::str("1"), "angular ceiling"},
            {{K("condition_T"), K("shells"), I(0), K("active_pocket_checks")}, Value::integer(-1), "pocket count"},
            {{K("condition_D"), K("boxes")}, Value::real(1.5), "box count"},
            {{K("condition_P"), K("total_boxes")}, Value::integer(1), "Box total"},
            {{K("condition_P"), K("covered_witness_orientations")}, Value::integer(0), "witness orientation count"},
            {{K("condition_P"), K("covered_witness_orientations")}, Value::integer(3), "witness orientation count"},
            {{K("condition_P"), K("covered_witness_orientations")}, Value::boolean(true), "witness orientation count"},
            {{K("condition_P"), K("covered_witness_orientations")}, Value::real(2.0), "witness orientation count"},
            {{K("condition_P"), K("covered_witness_orientations")}, Value::str("2"), "witness orientation count"},
            {{K("condition_P"), K("rects"), I(0), K("max_ub")}, Value::real(1e-12), "residual"},
            {{K("condition_T"), K("shells"), I(0), K("max_zero_region_ub")}, Value::real(std::nan("")), "residual"},
        };
        for (size_t index = 0; index < rows.size(); index++) {
            Value tampered = receipt;
            Value* parent = &tampered.at("checks");
            const auto& path = rows[index].path;
            for (size_t k = 0; k + 1 < path.size(); k++)
                parent = path[k].is_str() ? &parent->at(path[k].s) : &parent->at((long)path[k].as_i64());
            const Value& last = path.back();
            if (last.is_str()) parent->set(last.s, rows[index].value);
            else parent->at((long)last.as_i64()) = rows[index].value;
            util::write_file(receipt_path, js::dump(tampered));
            std::string out = P("bad-row-" + std::to_string(index) + ".json");
            Run r = run_global("check_d5_global_passage", receipt_path, out, cert);
            require(r.code != 0 && r.output.find(rows[index].text) != std::string::npos && !util::exists(out), "row case " + std::to_string(index) + ": " + r.output);
        }
        Value missing = receipt;
        missing.at("checks").at("condition_P").erase("covered_witness_orientations");
        util::write_file(receipt_path, js::dump(missing));
        Run m = run_global("check_d5_global_passage", receipt_path, P("missing-witness-count.json"), cert);
        require(m.code != 0 && m.output.find("witness orientation count") != std::string::npos);
        require(!util::exists(P("missing-witness-count.json")));
        util::write_file(receipt_path, "{\"status\":\"FAILED\"," + js::dump(receipt).substr(1));
        Run d = run_global("check_d5_global_passage", receipt_path, P("duplicate.json"), cert);
        require(d.code != 0 && d.output.find("Duplicate JSON field") != std::string::npos && !util::exists(P("duplicate.json")));
        for (const auto& n : util::list_dir(temp)) util::remove_file(util::join(temp, n));
        ::rmdir(temp.c_str());
        std::cout << "D5 GLOBAL-PASSAGE REGRESSIONS PASSED" << std::endl;
        return 0;
    });
}
