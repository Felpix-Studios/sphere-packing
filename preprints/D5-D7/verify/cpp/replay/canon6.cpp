#include "canon6.hpp"

#include "../common/cli.hpp"
#include "../common/pyerr.hpp"
#include "../common/util.hpp"

namespace canon6 {

using js::Value;
using py::Q;
using py::require;

std::string verifier_path() { return util::join(cli::package_root(), "verify/cpp/D6/d6.cpp"); }
std::string driver_path() { return util::join(cli::package_root(), "verify/cpp/replay/canon6.cpp"); }

// `for x in value`: the items of a list, the characters of a str, the keys of a dict; TypeError for the rest.
static std::vector<Value> py_iter(const Value& v) {
    if (v.is_array()) return v.arr;
    std::vector<Value> out;
    if (v.is_str()) {
        for (size_t i = 0; i < v.s.size();) {
            unsigned char c = (unsigned char)v.s[i];
            size_t n = c < 0x80 ? 1 : c >= 0xf0 ? 4 : c >= 0xe0 ? 3 : 2;
            out.push_back(Value::str(v.s.substr(i, n)));
            i += n;
        }
        return out;
    }
    if (v.is_object()) {
        for (const auto& k : v.keys) out.push_back(Value::str(k));
        return out;
    }
    const char* name = v.is_null() ? "NoneType" : v.is_bool() ? "bool" : v.is_int() ? "int" : "float";
    throw py::TypeError(std::string("'") + name + "' object is not iterable");
}

Inputs parse_inputs(const std::string& certificate) {
    Inputs in;
    in.data = js::parse(util::read_file(certificate));  // json.loads(Path(certificate).read_text())
    const Value& data = in.data;
    require(data.at("dimension").is_int() && data.at("dimension").as_i64() == 6);
    require(js::equal(data.at("certificate_type"), Value::str("d6_coupled_nested_bonferroni_v1")));
    d6::init_module();                // load_module(verifier): ctx.dps = 65 and the import-time environment check
    d6::check_binary64_environment();  // V.check_binary64_environment()
    in.rho = d6::parse_rat(data.at("R_sq"), "R_sq");
    require(Q(3L, 2L) < in.rho && in.rho < Q(2L));
    for (const auto& x : py_iter(data.at("shells"))) in.shells.push_back(d6::parse_rat(x, "shell"));
    if (in.shells.empty()) throw py::IndexError("list index out of range");
    require(in.shells[0] > Q(2L));
    for (size_t i = 0; i + 1 < in.shells.size(); i++) require(in.shells[i] < in.shells[i + 1]);
    require(in.shells.back().pow(2) >= Q(12L) - Q(4L) / (in.rho - Q(1L)));
    require(in.shells.back().pow(2) < Q(4L) * in.rho);
    for (const auto& d : py_iter(data.at("degs"))) in.degs.push_back(d6::parse_pos_int(d, "degree", true));
    require(in.degs.size() == in.shells.size() && in.shells.size() == data.at("Bs").size());
    for (size_t j = 0; j < in.degs.size(); j++) {
        long degree = in.degs[j];
        require((long)data.at("Bs").at((long)j).size() == degree + 1);
        py::Block block;
        for (long k = 0; k <= degree; k++) {
            std::string name = "Bs[" + std::to_string(j) + "][" + std::to_string(k) + "]";
            py::Matrix matrix = d6::parse_sym_matrix(data.at("Bs").at((long)j).at(k), degree + 1 - k, name);
            d6::exact_ldlt_psd(matrix, name);
            block.push_back(matrix);
        }
        in.Bs.push_back(block);
    }
    return in;
}

}  // namespace canon6
