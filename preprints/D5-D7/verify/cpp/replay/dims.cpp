#include "dims.hpp"

#include "../D5/d5.hpp"
#include "../common/pyerr.hpp"
#include "canon5.hpp"

namespace dims {

Ops ops(long dim) {
    Ops o;
    if (dim == 5) {
        o.init = [] { d5::init_module(); };
        o.verify_certificate = [](const std::string& cert, const StageHooks& h) {
            d5::Hooks hooks;
            hooks.pair_max_depth = h.pair_max_depth;
            hooks.captured = h.captured;
            if (h.condition_T)
                hooks.condition_T = [&h](const py::Arb&, const py::Arb&, const std::vector<py::Q>& shells, const std::vector<long>& degs,
                                         const std::vector<py::Block>& Bs) { return h.condition_T(shells, degs, Bs); };
            return d5::verify_certificate(cert, nullptr, true, hooks);
        };
        o.root_upper = [](const py::Q& umax) { return py::Q::from_double(d5::arb_upper_f64(d5::frac_to_arb(umax))); };
        polylemma::Namespace& V = o.lemma_namespace;
        V.build_RB_monomial_3d = d5::build_RB_monomial_3d;
        V.convert = [](const py::QT3& C, const py::Q& lo0, const py::Q& hi0, const py::Q& lo1, const py::Q& hi1, const py::Q& lo2, const py::Q& hi2) {
            return d5::tensor3_monomial_to_bernstein_f64_with_err(C, d5::frac_to_arb(lo0), d5::frac_to_arb(hi0), d5::frac_to_arb(lo1), d5::frac_to_arb(hi1),
                                                                  d5::frac_to_arb(lo2), d5::frac_to_arb(hi2));
        };
        V.arb_upper_f64 = d5::arb_upper_f64;
        V.arb_lower_f64 = d5::arb_lower_f64;
        V.frac_to_arb = d5::frac_to_arb;
        o.parse_inputs = [](const std::string& cert, js::Value& data, py::Q& rho, std::vector<py::Q>& shells, std::vector<long>& degs,
                            std::vector<py::Block>& Bs) {
            canon5::Inputs in = canon5::parse_inputs(cert);
            data = in.data; rho = in.rho; shells = in.shells; degs = in.degs; Bs = in.Bs;
        };
        o.verifier_source = canon5::verifier_path();
        return o;
    }
#ifdef HAVE_D6
    if (dim == 6) return ops6();
#endif
    throw py::ValueError("dimension " + std::to_string(dim) + " is not ported yet");
}

}  // namespace dims

#include "../common/polylemma.hpp"
#include "canon5.hpp"
#include "dims_controls.hpp"

namespace dimsc {

Stage stage(long dim) {
    Stage s;
    s.dim = dim;
    if (dim == 5) {
        s.init = [] { d5::init_module(); };
        s.frac_to_arb = d5::frac_to_arb;
        s.condition_D = [](const py::Arb& R, const std::vector<py::Q>& sh, const py::Q& e, const std::vector<long>& rs, const std::vector<py::Matrix>& As,
                           const std::vector<py::Q>& z, const std::vector<py::Q>& c) { return d5::verify_condition_D(R, sh, e, rs, As, z, c); };
        s.condition_P = [](const py::Arb& R, const std::vector<py::Q>& sh, const py::Q& e, const std::vector<long>& rs, long D,
                           const std::vector<py::Matrix>& As, const std::vector<py::Poly>& H) { return d5::verify_condition_P(R, sh, e, rs, D, As, H, {}); };
        s.condition_T_options = [](const py::Arb& R, const py::Arb& R2, const std::vector<py::Q>& sh, const std::vector<long>& degs,
                                   const std::vector<py::Block>& Bs, long skip, Lemma lemma, const js::Value* component) {
            d5::TOptions o;
            o.skip_shell = skip;
            o.lemma = (d5::LemmaMode)lemma;
            d5::Component c;
            if (component) { c = canon5::component_of(*component); o.component = &c; }
            return d5::verify_condition_T(R, R2, sh, degs, Bs, o);
        };
        s.condition_T = [s](const py::Arb& R, const py::Arb& R2, const std::vector<py::Q>& sh, const std::vector<long>& degs, const std::vector<py::Block>& Bs) {
            return s.condition_T_options(R, R2, sh, degs, Bs, -1, Lemma::kReal, nullptr);
        };
        s.require_lemma = [](const js::Value& lemma, const std::vector<py::Q>& sh, const std::vector<long>& degs, const std::vector<py::Block>& Bs) {
            return polylemma::require_lemma(lemma, 5, sh, degs, Bs, false);
        };
        s.exact_digest = [](const std::vector<py::Q>& sh, const std::vector<long>& degs, const std::vector<py::Block>& Bs) {
            return polylemma::exact_input_digest(5, sh, degs, Bs);
        };
        return s;
    }
#ifdef HAVE_D6
    if (dim == 6) return stage6();
#endif
    throw py::ValueError("dimension " + std::to_string(dim) + " is not ported yet");
}

}  // namespace dimsc
