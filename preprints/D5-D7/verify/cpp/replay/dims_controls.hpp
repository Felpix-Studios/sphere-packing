// Per-dimension stage functions used by the shared controls (domain, guard, T-domain).
#pragma once
#include <functional>
#include <vector>

#include "../common/arbx.hpp"
#include "../common/json.hpp"
#include "../common/tensor.hpp"

namespace dimsc {

enum class Lemma { kReal, kStubModule, kStubFunction, kOptimized };

struct Stage {
    long dim = 0;
    std::function<void()> init;
    std::function<py::Arb(const py::Q&)> frac_to_arb;
    std::function<js::Value(const py::Arb&, const std::vector<py::Q>&, const py::Q&, const std::vector<long>&, const std::vector<py::Matrix>&,
                            const std::vector<py::Q>&, const std::vector<py::Q>&)>
        condition_D;  // (R, shells, d_end_basis, rs, As, z, c_Bs)
    std::function<js::Value(const py::Arb&, const std::vector<py::Q>&, const py::Q&, const std::vector<long>&, long, const std::vector<py::Matrix>&,
                            const std::vector<py::Poly>&)>
        condition_P;  // (R, shells, d_end_basis, rs, D, As, H_Bs), failure depth 60, no witnesses
    // verify_condition_T; skip_shell >= 0 drops that shell from the loop (t_domain_controls)
    std::function<js::Value(const py::Arb&, const py::Arb&, const std::vector<py::Q>&, const std::vector<long>&, const std::vector<py::Block>&)>
        condition_T;
    std::function<js::Value(const py::Arb&, const py::Arb&, const std::vector<py::Q>&, const std::vector<long>&, const std::vector<py::Block>&, long,
                            Lemma, const js::Value* component)>
        condition_T_options;
    // _require_polynomial_lemma(lemma, dim, shells, degs, Bs)
    std::function<js::Value(const js::Value&, const std::vector<py::Q>&, const std::vector<long>&, const std::vector<py::Block>&)> require_lemma;
    std::function<std::string(const std::vector<py::Q>&, const std::vector<long>&, const std::vector<py::Block>&)> exact_digest;
};

Stage stage(long dim);

#ifdef HAVE_D6
// Provided by the D6 part (D6/dims6.cpp, built through D6/build.inc.sh, which defines HAVE_D6).
Stage stage6();
#endif

}  // namespace dimsc
