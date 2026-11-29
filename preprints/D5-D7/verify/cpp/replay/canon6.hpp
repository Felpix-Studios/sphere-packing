// C++ port of the part of verify/replay/canonical_T_components_d6.py that the monolithic D6 replay
// runs: parse_inputs. The partition functions of that file (make_leaves, verify_cover, the AST
// edit that selects one shell) are used only by the guard controls, as the options of
// d6::verify_condition_T (component) and by dims6.cpp.
// Where a Python record names verify_d6_bonferroni.py, the C++ record names the C++ checker source
// verify/cpp/D6/d6.cpp, which has the same role (see verifier_path).
#pragma once
#include <string>
#include <vector>

#include "../D6/d6.hpp"
#include "../common/json.hpp"

namespace canon6 {

struct Inputs {
    js::Value data;
    py::Q rho;
    std::vector<py::Q> shells;
    std::vector<long> degs;
    std::vector<py::Block> Bs;
};

// parse_inputs(certificate, verifier): ordinary json.loads of the certificate, the checker's own
// import-time environment checks, exact parsing, and the exact LDL^T PSD check of every B block.
Inputs parse_inputs(const std::string& certificate);
std::string verifier_path();  // verify/cpp/D6/d6.cpp
std::string driver_path();    // verify/cpp/replay/canon6.cpp, the file with the role of canonical_T_components_d6.py

}  // namespace canon6
