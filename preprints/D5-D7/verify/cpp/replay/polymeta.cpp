#include "polymeta.hpp"

#include <cmath>
#include <functional>
#include <regex>

#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "../common/pyfloat.hpp"
#include "../common/util.hpp"

namespace polymeta {

using js::Value;
using py::Q;
using py::require;

std::string exact_identity(const Value& data) {
    std::function<Value(const Value&)> entries = [&](const Value& x) -> Value {
        if (x.is_array()) { Value out = Value::array(); for (const auto& v : x.arr) out.push(entries(v)); return out; }
        require(x.is_int() || x.is_str());
        return Value::str(cli::fraction(x).str());
    };
    Value record = Value::object();
    record.set("dimension", data.at("dimension"));
    Value sh = Value::array();
    for (const auto& x : data.at("shells").arr) sh.push(Value::str(cli::fraction(x).str()));
    record.set("shells", sh);
    record.set("degs", data.at("degs"));
    record.set("Bs", entries(data.at("Bs")));
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    return util::sha256_hex(js::dump(record, o));
}

// float.fromhex for the strings float.hex produces (and plain finite hex floats).
static double fromhex(const std::string& s) {
    if (s == "inf") return INFINITY;
    if (s == "-inf") return -INFINITY;
    if (s == "nan") return NAN;
    char* end = nullptr;
    double v = std::strtod(s.c_str(), &end);
    require(end && *end == '\0', "invalid hexadecimal floating-point string");
    return v;
}

bool audit(const Value& data, const polylemma::Namespace& V, const std::vector<Q>& shells, const std::vector<long>& degs,
           const std::vector<py::Block>& Bs, const Value& lemma) {
    require(lemma.at("status").s == "COMPLETE_OUTWARD_POLYNOMIAL_NONPOSITIVITY_PASS");
    require(lemma.at("version").s == "fresh-outward-polynomial-cap-v1");
    require(js::equal(lemma.at("dimension"), data.at("dimension")));
    require(lemma.at("exact_polynomial_input_sha256").s == exact_identity(data));
    require(lemma.at("helper_sha256").s == polylemma::helper_sha256_pinned() && lemma.at("Cplusplus_core_sha256").s == polylemma::EXPECTED_CORE);
    require(lemma.at("positive_overlap_T_proved").is_bool() && !lemma.at("positive_overlap_T_proved").b);
    const Value& compiled = lemma.at("compile_and_environment");
    require(compiled.at("source_sha256").s == polylemma::EXPECTED_CORE);
    Value want = Value::array();
    for (const char* a : {"-O3", "-std=c++17", "-ffp-contract=off", "-fno-fast-math", "-shared", "-fPIC"}) want.push(Value::str(a));
    require(js::equal(compiled.at("compiler_arguments"), want));
    require(compiled.at("fresh_compile").is_bool() && compiled.at("fresh_compile").b && compiled.at("IEEE754_environment_pass").is_bool() &&
            compiled.at("IEEE754_environment_pass").b);
    static const std::regex HEX64("[0-9a-f]{64}");
    require(compiled.at("binary_sha256").is_str() && std::regex_match(compiled.at("binary_sha256").s, HEX64));
    require(lemma.at("shells").size() == shells.size());
    long sum = 0;
    for (const auto& x : lemma.at("shells").arr) sum += x.at("boxes").as_i64();
    require(js::equal(lemma.at("total_boxes"), Value::integer(sum)) && sum > 0);
    std::vector<py::QT3> tensors;
    for (size_t j = 0; j < shells.size(); j++) tensors.push_back(V.build_RB_monomial_3d(Bs[j], degs[j]));
    for (size_t j = 0; j < shells.size(); j++) {
        const Value& record = lemma.at("shells").at((long)j);
        require(js::equal(record.at("shell_index"), Value::integer((long)j)));
        require(record.at("boxes").is_int() && record.at("boxes").as_i64() > 0);
        require(js::equal(record.at("active_geometry_checks"), Value::integer(0)) && js::equal(record.at("Arb_callbacks"), Value::integer(0)));
        const Value& value = record.at("maximum_polynomial_upper_bound");
        require(value.is_number() && std::isfinite(value.as_double()) && value.as_double() <= 0);
        require(record.at("PSD_clippings").is_int() && record.at("PSD_clippings").as_i64() >= 0);
        Q maximum = Q(1L) - Q(2L) / shells[j].pow(2);
        require(cli::fraction(record.at("umax")) == maximum);
        double endpoint = fromhex(record.at("root_upper_binary64").s);
        require(std::isfinite(endpoint) && maximum <= Q::from_double(endpoint) && Q::from_double(endpoint) < Q(1L));
        long n = 0;
        for (size_t k = j; k < degs.size(); k++) n = std::max(n, degs[k]);
        py::QT3 total(n + 1, n + 1, n + 1);
        for (size_t k = j; k < shells.size(); k++)
            for (long a = 0; a <= degs[k]; a++)
                for (long b = 0; b <= degs[k]; b++)
                    for (long c = 0; c <= degs[k]; c++) total(a, b, c) += tensors[k](a, b, c);
        Q e = Q::from_double(endpoint);
        auto [B, error] = V.convert(total, Q(-1L), e, Q(-1L), e, Q(-1L), e);
        require(util::sha256_hex(B.bytes()) == record.at("root_B_bytes_sha256").s);
        require(py::float_hex(error) == record.at("root_error_binary64").s);
    }
    return true;
}

}  // namespace polymeta
