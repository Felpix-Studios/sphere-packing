// Per-dimension operations used by the shared replay programs (stage consumer, endpoint).
#pragma once
#include <functional>
#include <string>
#include <vector>

#include "../common/json.hpp"
#include "../common/tensor.hpp"
#include "../common/polylemma.hpp"
#include "stages.hpp"

namespace dims {

struct StageHooks {
    int pair_max_depth = 60;
    std::function<void(const std::string&, const js::Value&)> captured;
    // Replaces verify_condition_T; receives the values the canonical driver parsed.
    std::function<js::Value(const std::vector<py::Q>&, const std::vector<long>&, const std::vector<py::Block>&)> condition_T;
};

struct Ops {
    std::function<void()> init;                                                  // module import: ctx.dps and environment checks
    std::function<js::Value(const std::string&, const StageHooks&)> verify_certificate;  // verbose, receipt not written
    stages::RootFn root_upper;
    polylemma::Namespace lemma_namespace;  // the checker functions prove() and the metadata audit use
    // canonical parse_inputs(certificate): data, rho, shells, degs, Bs (exact PSD checked)
    std::function<void(const std::string&, js::Value&, py::Q&, std::vector<py::Q>&, std::vector<long>&, std::vector<py::Block>&)> parse_inputs;
    std::string verifier_source;           // C++ checker source named in records (verify/cpp/D{n}/d{n}.cpp)
};

Ops ops(long dim);

#ifdef HAVE_D6
// Provided by the D6 part (D6/dims6.cpp, built through D6/build.inc.sh, which defines HAVE_D6).
Ops ops6();
#endif

}  // namespace dims
