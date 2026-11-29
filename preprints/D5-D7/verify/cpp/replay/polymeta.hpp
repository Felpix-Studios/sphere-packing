// C++ port of exact_identity() and audit() of verify/replay/audit_polynomial_lemma_metadata.py:
// rebind a completed polynomial lemma record to the exact certificate inputs and recompute its
// root Bernstein arrays and error radii bit for bit.
#pragma once
#include <string>
#include <vector>

#include "../common/json.hpp"
#include "../common/polylemma.hpp"

namespace polymeta {

std::string exact_identity(const js::Value& data);
// Throws py::AssertionError on any mismatch; returns true otherwise.
bool audit(const js::Value& data, const polylemma::Namespace& V, const std::vector<py::Q>& shells, const std::vector<long>& degs,
           const std::vector<py::Block>& Bs, const js::Value& lemma);

}  // namespace polymeta
