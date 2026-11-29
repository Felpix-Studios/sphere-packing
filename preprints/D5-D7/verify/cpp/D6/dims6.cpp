// Dimension 6 branch of the per-dimension tables of the shared replay programs. replay/dims.cpp, built
// with -DHAVE_D6=1, calls dims::ops6() and dimsc::stage6() for dimension 6; this file defines them
// (build.sh sources D6/build.inc.sh, which sets D6_OBJ and the define). The shared programs (stage
// consumer, endpoint check, guard, T-domain and domain controls) are compiled unchanged.
#include "../replay/canon6.hpp"
#include "../replay/dims.hpp"
#include "../replay/dims_controls.hpp"
#include "../common/pyerr.hpp"
#include "../common/polylemma.hpp"
#include "d6.hpp"

namespace dims {

Ops ops6() {
    Ops o;
    o.init = [] { d6::init_module(); };
    o.verify_certificate = [](const std::string& cert, const StageHooks& h) {
        d6::Hooks hooks;
        hooks.pair_max_depth = h.pair_max_depth;
        hooks.captured = h.captured;
        if (h.condition_T)
            hooks.condition_T = [&h](const py::Arb&, const py::Arb&, const std::vector<py::Q>& shells, const std::vector<long>& degs,
                                     const std::vector<py::Block>& Bs) { return h.condition_T(shells, degs, Bs); };
        return d6::verify_certificate(cert, nullptr, true, hooks);
    };
    o.root_upper = [](const py::Q& umax) { return py::Q::from_double(d6::fraction_upper_f64(umax)); };
    o.lemma_namespace = d6::lemma_namespace();
    o.parse_inputs = [](const std::string& cert, js::Value& data, py::Q& rho, std::vector<py::Q>& shells, std::vector<long>& degs,
                        std::vector<py::Block>& Bs) {
        canon6::Inputs in = canon6::parse_inputs(cert);
        data = in.data; rho = in.rho; shells = in.shells; degs = in.degs; Bs = in.Bs;
    };
    o.verifier_source = canon6::verifier_path();
    return o;
}

}  // namespace dims

namespace dimsc {

// A component row of the guard controls (index, shell_index, path, root, box) as d6::Component.
static d6::Component component_of(const js::Value& row) {
    d6::Component c;
    c.shell_index = row.at("shell_index").as_i64();
    for (const auto& e : row.at("path").arr) {
        py::require(e.at(0L).is_int() && e.at(1L).is_int());
        c.path.push_back({e.at(0L).as_i64(), e.at(1L).as_i64()});
    }
    for (int i = 0; i < 6; i++) {
        c.root[i] = py::Q::parse(row.at("root").at((long)i).as_str());
        c.box[i] = py::Q::parse(row.at("box").at((long)i).as_str());
    }
    return c;
}

Stage stage6() {
    Stage s;
    s.dim = 6;
    s.init = [] { d6::init_module(); };
    s.frac_to_arb = d6::frac_to_arb;
    s.condition_D = [](const py::Arb& R, const std::vector<py::Q>& sh, const py::Q& e, const std::vector<long>& rs, const std::vector<py::Matrix>& As,
                       const std::vector<py::Q>& z, const std::vector<py::Q>& c) { return d6::verify_condition_D(R, sh, e, rs, As, z, c); };
    s.condition_P = [](const py::Arb& R, const std::vector<py::Q>& sh, const py::Q& e, const std::vector<long>& rs, long D,
                       const std::vector<py::Matrix>& As, const std::vector<py::Poly>& H) { return d6::verify_condition_P(R, sh, e, rs, D, As, H, 60); };
    s.condition_T_options = [](const py::Arb& R, const py::Arb& R2, const std::vector<py::Q>& sh, const std::vector<long>& degs,
                               const std::vector<py::Block>& Bs, long skip, Lemma lemma, const js::Value* component) {
        d6::TOptions o;
        o.skip_shell = skip;
        o.lemma = (d5::LemmaMode)lemma;
        d6::Component c;
        if (component) { c = component_of(*component); o.component = &c; }
        return d6::verify_condition_T(R, R2, sh, degs, Bs, o);
    };
    s.condition_T = [s](const py::Arb& R, const py::Arb& R2, const std::vector<py::Q>& sh, const std::vector<long>& degs, const std::vector<py::Block>& Bs) {
        return s.condition_T_options(R, R2, sh, degs, Bs, -1, Lemma::kReal, nullptr);
    };
    s.require_lemma = [](const js::Value& lemma, const std::vector<py::Q>& sh, const std::vector<long>& degs, const std::vector<py::Block>& Bs) {
        return polylemma::require_lemma(lemma, 6, sh, degs, Bs, false);
    };
    s.exact_digest = [](const std::vector<py::Q>& sh, const std::vector<long>& degs, const std::vector<py::Block>& Bs) {
        return polylemma::exact_input_digest(6, sh, degs, Bs);
    };
    return s;
}

}  // namespace dimsc
