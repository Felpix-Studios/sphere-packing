// See global_tests.hpp.
#include "global_tests.hpp"

#include <stdlib.h>
#include <unistd.h>

#include <cmath>
#include <filesystem>
#include <limits>

#include "../common/cli.hpp"
#include "../common/json.hpp"
#include "../common/polylemma.hpp"
#include "../common/pyerr.hpp"
#include "../common/util.hpp"

namespace d6tests {

using js::Value;
using py::require;

namespace {

struct Run {
    int code;
    std::string output;  // stdout and stderr together; the tests only search it
};

// run_checker(receipt, output): the checker program, as the Python test runs the checker script.
Run run_checker(const std::string& receipt, const std::string& output) {
    Run r;
    r.code = util::run_capture({util::join(cli::bin_dir(), "check_d6_global_passage"), receipt, output}, r.output);
    return r;
}

struct TempDir {
    std::string path;
    explicit TempDir(const std::string& prefix) {
        path = util::make_temp_dir(prefix);
    }
    ~TempDir() {
        std::error_code ec;
        std::filesystem::remove_all(path, ec);
    }
    std::string join(const std::string& name) const { return util::join(path, name); }
};

Value read_json(const std::string& path) { return js::parse(util::read_file(path)); }
void write_json(const std::string& path, const Value& v) { util::write_file(path, js::dump(v)); }

std::string package_certificate() {
    return util::join(polylemma::package_root(), "data/D6/D6_BONF_R8_5_2BLK.json");
}

// Set "a.b.0.c" = value inside v, as the Python test's key walk does (decimal parts index lists).
void set_path(Value& v, const std::string& dotted, const Value& value) {
    std::vector<std::string> parts;
    size_t i = 0;
    while (true) {
        size_t j = dotted.find('.', i);
        parts.push_back(dotted.substr(i, j == std::string::npos ? std::string::npos : j - i));
        if (j == std::string::npos) break;
        i = j + 1;
    }
    auto is_index = [](const std::string& s) { return !s.empty() && s.find_first_not_of("0123456789") == std::string::npos; };
    Value* node = &v;
    for (size_t k = 0; k + 1 < parts.size(); k++) node = is_index(parts[k]) ? &node->at(std::stol(parts[k])) : &node->at(parts[k]);
    if (is_index(parts.back())) node->at(std::stol(parts.back())) = value;
    else node->set(parts.back(), value);
}

Value ints(std::initializer_list<long> xs) {
    Value a = Value::array();
    for (long x : xs) a.push(Value::integer(x));
    return a;
}

}  // namespace

void test_external_receipt_directory(const std::string& archival_receipt) {
    TempDir tmp("d6-global-external-");
    std::string receipt = tmp.join("receipt.json");
    std::string output = util::join(util::join(tmp.path, "nested"), "global.json");
    Value fresh_style = read_json(archival_receipt);
    fresh_style.set("certificate_path", Value::str(package_certificate()));
    write_json(receipt, fresh_style);
    Run result = run_checker(receipt, output);
    require(result.code == 0, result.output);
    require(util::exists(output) && js::equal(read_json(output).at("status"), Value::str("PASS")));
}

void test_tampered_receipt_numeric_fields_are_rejected(const std::string& archival_receipt) {
    Value original = read_json(archival_receipt);
    original.set("certificate_path", Value::str(package_certificate()));
    const std::pair<const char*, Value> cases[3] = {{"exact_U6_bound", Value::str("0")}, {"claimed_density_bound", Value::str("1/2")}, {"dimension", Value::real(6.0)}};
    for (const auto& [field, value] : cases) {
        TempDir tmp("d6-global-tampered-");
        std::string receipt = tmp.join("receipt.json");
        std::string output = tmp.join("global.json");
        Value tampered = original;
        tampered.set(field, value);
        write_json(receipt, tampered);
        Run result = run_checker(receipt, output);
        require(result.code != 0 && result.output.find(std::string("receipt field ") + field + " does not match") != std::string::npos, result.output);
        require(!util::exists(output));
    }
}

void test_stage_structure(const std::string& archival_receipt, long positive_d_boxes) {
    Value original = read_json(archival_receipt);
    original.set("verifier_version", Value::str("d6-certification-v4"));
    original.set("certificate_path_base", Value::str("package"));
    original.set("certificate_path", Value::str("data/D6/D6_BONF_R8_5_2BLK.json"));
    const double nan = std::numeric_limits<double>::quiet_NaN();
    Value rect_bool = Value::array();
    rect_bool.push(Value::boolean(false));
    rect_bool.push(Value::integer(0));
    Value rect_float = Value::array();
    rect_float.push(Value::integer(0));
    rect_float.push(Value::real(0.0));
    const std::vector<std::pair<std::string, Value>> cases = {
        {"checks.condition_P.rects", Value::array()},
        {"checks.condition_T.shells", Value::array()},
        {"checks.condition_P.rects.1.rect", ints({0, 0})},
        {"checks.condition_P.rects.0.rect", rect_bool},
        {"checks.condition_P.rects.0.rect", rect_float},
        {"checks.condition_P.rects.0.rect", ints({0, 3})},
        {"checks.condition_P.rects.0.boxes", Value::integer(0)},
        {"checks.condition_P.total_boxes", Value::real(215900.0)},
        {"checks.condition_P.rects.0.max_ub", Value::real(0.01)},
        {"checks.condition_T.shells.0.shell_index", Value::integer(1)},
        {"checks.condition_T.shells.0.shell_index", Value::boolean(false)},
        {"checks.condition_T.shells.0.boxes", Value::integer(1)},
        {"checks.condition_T.shells.0.active_pocket_checks", Value::integer(-1)},
        {"checks.condition_T.shells.0.umax", Value::str("1")},
        {"checks.condition_T.shells.1.d_lo", Value::str("2")},
        {"checks.condition_T.shells.0.max_zero_region_ub", Value::real(nan)},
        {"checks.condition_D.max_upper_bound", Value::boolean(false)},
        {"checks.condition_T.total_boxes", Value::integer(1)},
        {"checks.condition_P.passed", Value::integer(1)},
        {"arb_density_enclosure", Value::str("invented")},
        {"arb_density_upper_f64", Value::real(0.5)},
        {"certificate_sha256", Value::str(std::string(64, '0'))},
        {"certificate_path", Value::str("data/missing")},
    };
    TempDir tmp("d6-stage-structure-");
    std::string receipt = tmp.join("receipt.json"), output = tmp.join("result.json");
    for (const auto& [field, value] : cases) {
        Value forged = original;
        set_path(forged, field, value);
        write_json(receipt, forged);
        require(run_checker(receipt, output).code != 0 && !util::exists(output), field);
    }
    {
        std::string text = js::dump(original);
        const std::string needle = "\"passed\": true", with = "\"passed\": false, \"passed\": true";
        size_t at = text.find(needle);
        require(at != std::string::npos);
        text.replace(at, needle.size(), with);
        util::write_file(receipt, text);
        Run duplicate = run_checker(receipt, output);
        require(duplicate.code != 0 && duplicate.output.find("duplicate JSON field: passed") != std::string::npos && !util::exists(output));
    }
    original.set("total_seconds", Value::integer(0));
    Value& checks = original.at("checks");
    for (auto& stage : checks.vals) stage.set("seconds", Value::integer(0));
    checks.at("condition_D").set("boxes", Value::integer(positive_d_boxes));
    checks.at("condition_D").set("max_upper_bound", Value::real(-1.0));
    Value& pairs = checks.at("condition_P");
    for (auto& row : pairs.at("rects").arr) {
        row.set("boxes", Value::integer(1));
        row.set("max_ub", Value::real(-1.0));
    }
    pairs.set("total_boxes", Value::integer((long)pairs.at("rects").size()));
    Value& triples = checks.at("condition_T");
    for (auto& row : triples.at("shells").arr) {
        row.set("boxes", Value::integer(1));
        row.set("active_pocket_checks", Value::integer(0));
        row.set("max_zero_region_ub", Value::real(-1.0));
    }
    triples.set("total_boxes", Value::integer((long)triples.at("shells").size()));
    write_json(receipt, original);
    require(run_checker(receipt, output).code == 0);
    original.set("verifier_version", Value::str("d6-certification-v3"));
    write_json(receipt, original);
    require(run_checker(receipt, output).code == 0);
    require(run_checker(archival_receipt, output).code == 0);
    Value result = read_json(output);
    require(js::equal(result.at("centre_count_excess").at("upper_bound_for_L_ge_1"), Value::str("728/L")));
    require(js::equal(result.at("occupied_volume_excess").at("upper_bound_for_L_ge_1"), Value::str("4095/L")));
}

std::string fresh_global_controls(const std::string& package_in, const std::string& receipt_in, const std::string& out) {
    std::string package = util::resolve(package_in);
    std::string receipt = util::resolve(receipt_in);
    std::string certificate = util::join(package, "data/D6/D6_BONF_R8_5_2BLK.json");
    Value original = read_json(receipt);
    require(js::equal(original.at("verifier_version"), Value::str("d6-certification-v4")));
    require(js::equal(original.at("certificate_path_base"), Value::str("package")));
    require(js::equal(original.at("certificate_sha256"), Value::str(util::sha256_file(certificate))));
    {
        TempDir tmp("d6-v4-controls-");
        std::string external = tmp.join("receipt.json");
        std::string output = util::join(util::join(tmp.path, "nested"), "global.json");
        write_json(external, original);
        Run completed = run_checker(external, output);
        require(completed.code == 0, completed.output);
        require(js::equal(read_json(output).at("status"), Value::str("PASS")));
        const std::pair<const char*, Value> forgeries[3] = {{"exact_U6_bound", Value::str("0")}, {"claimed_density_bound", Value::str("1/2")}, {"dimension", Value::real(6.0)}};
        for (const auto& [field, value] : forgeries) {
            Value forged = original;
            forged.set(field, value);
            write_json(external, forged);
            util::remove_file(output);
            completed = run_checker(external, output);
            require(completed.code != 0 && !util::exists(output), field);
            write_json(external, original);
            require(run_checker(external, output).code == 0);
        }
    }
    // The supplied positive synthetic fixture hardcodes three D boxes for its two-shell input; a
    // three-shell target requires four D intervals. Only that fixture count is a parameter.
    long boxes = (long)original.at("shells").size() + 1;
    test_stage_structure(receipt, boxes);
    std::string transport = util::join(cli::bin_dir(), "test_d6_endpoint_transport");
    std::string transport_output;
    int code = util::run_capture({transport}, transport_output);
    require(code == 0, transport_output);
    Value result = Value::object();
    result.set("status", Value::str("PASS"));
    result.set("fixture", Value::str("fresh v4 package-relative receipt"));
    result.set("receipt_sha256", Value::str(util::sha256_file(receipt)));
    result.set("certificate_sha256", Value::str(util::sha256_file(certificate)));
    result.set("canonical_stage_mutation_controls", Value::boolean(true));
    result.set("external_v4_positive_and_three_negative_controls", Value::boolean(true));
    result.set("canonical_endpoint_transport_controls", Value::boolean(true));
    result.set("positive_synthetic_D_box_count", Value::integer(boxes));
    // Python records an AST-identity check of the fixture edit; in C++ the box count is an argument.
    result.set("fixture_count_is_a_parameter_of_the_cpp_test", Value::boolean(true));
    result.set("canonical_test_sha256", Value::str(util::sha256_file(util::join(package, "verify/cpp/D6/global_tests.cpp"))));
    std::string text = js::dump_indent2(result) + "\n";
    util::write_file(util::resolve(out), text);
    return text;
}

}  // namespace d6tests
