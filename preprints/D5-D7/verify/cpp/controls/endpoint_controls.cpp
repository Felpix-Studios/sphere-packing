// C++ port of verify/controls/endpoint_controls.py: alter one record of a finished replay output at
// a time, require check_endpoint to fail, and restore the original bytes.
//   endpoint_controls N REPLAY_OUTPUT_DIR
#include <functional>

#include "../common/cli.hpp"

using js::Value;

static bool run(long dim, const std::string& directory) {
    std::string out;
    int rc = util::run_capture({util::join(cli::bin_dir(), "check_endpoint"), std::to_string(dim), directory}, out);
    return rc == 0 && out.find("ENDPOINT D" + std::to_string(dim) + ": PASS") != std::string::npos;
}

int main(int argc, char** argv) {
    return cli::run_main([&]() -> int {
        if (argc != 3 || (std::string(argv[1]) != "5" && std::string(argv[1]) != "6")) throw cli::SystemExit("usage: endpoint_controls N REPLAY_OUTPUT_DIR");
        long dim = std::atol(argv[1]);
        std::string source = util::resolve(argv[2]);
        std::string lemma = dim == 5 ? "T/CANONICAL_T_LEMMA.json" : "fresh_T.json";
        std::vector<std::tuple<std::string, std::string, std::function<void(Value&)>>> mutations = {
            {"receipt_D_box_count", "complete/receipt.json",
             [](Value& d) { Value& b = d.at("checks").at("condition_D").at("boxes"); b = Value::integer(b.as_i64() + 1); }},
            {"fresh_status", "FRESH_COMPLETE.json", [](Value& d) { d.set("status", Value::str("PARTIAL")); }},
            {"archived_signs_flag", "FRESH_COMPLETE.json", [](Value& d) { d.set("archived_numerical_signs_consumed", Value::boolean(true)); }},
            {"T_lemma_shell_boxes", lemma,
             [](Value& d) { Value& b = d.at("checks").at("condition_T").at("shells").at(0L).at("boxes"); b = Value::integer(b.as_i64() + 1); }},
            {"domain_control_count", "domain_controls.json", [](Value& d) { d.at("controls").arr.pop_back(); }},
            {"global_density", "complete/global_passage.json", [](Value& d) { d.set("claimed_density_bound", Value::str("1/2")); }},
        };
        if (!run(dim, source)) throw cli::SystemExit("ENDPOINT CONTROLS: FAIL (unaltered output did not pass)");
        Value results = Value::object();
        for (auto& [name, rel, change] : mutations) {
            std::string path = util::join(source, rel);
            std::string original = util::read_file(path);
            bool ok;
            try {
                Value data = js::parse(original);
                change(data);
                util::write_file(path, js::dump_indent2(data) + "\n");
                ok = !run(dim, source);
            } catch (...) {
                util::write_file(path, original);
                throw;
            }
            util::write_file(path, original);
            results.set(name, Value::str(ok ? "rejected" : "ACCEPTED"));
        }
        if (!run(dim, source)) throw cli::SystemExit("ENDPOINT CONTROLS: FAIL (output did not pass after restore)");
        js::DumpOptions o;
        o.indent = 1;
        std::cout << js::dump(results, o) << std::endl;
        for (const auto& v : results.vals) if (v.s != "rejected") throw cli::SystemExit("ENDPOINT CONTROLS: FAIL");
        std::cout << "ENDPOINT CONTROLS D" << dim << ": PASS (" << results.size() << " rejections)" << std::endl;
        return 0;
    });
}
