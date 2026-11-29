// Shared functions of verify/replay/verify_stages_transfer.py (D5 and D6).
#pragma once
#include <functional>
#include <string>
#include <utility>

#include "../common/json.hpp"
#include "../common/rational.hpp"

namespace stages {

// The root's upper endpoint for an exact umax: D5 uses arb_upper_f64(frac_to_arb(umax)),
// D6 fraction_upper_f64(umax).
using RootFn = std::function<py::Q(const py::Q&)>;

std::string sha(const std::string& path);
js::Value strict_json(const std::string& path, long dim);
void same_T(const js::Value& a, const js::Value& b);
js::Value normalized_T(const js::Value& data);
void validate_T_stage(const js::Value& t, const js::Value& data);
std::pair<js::Value, js::Value> validate_T_lemma(const std::string& source_path, const std::string& lemma_path, const js::Value& candidate,
                                                 const std::string& verifier_path, long dim, const RootFn& root_upper);
long identity_controls(const js::Value& source, const js::Value& candidate);

}  // namespace stages
