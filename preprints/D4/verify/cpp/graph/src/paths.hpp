// Locations inside the package, mirroring the module-level constants of the Python checkers.
#pragma once
#include <string>

namespace d4g {

struct Paths {
    std::string pkg;         // package root (the folder that holds verify/ and data/)
    std::string graph;       // verify/graph (ROOT of reconstruct.py)
    std::string work;        // verify/graph/work
    std::string G;           // verify/graph/work/active/g-a74ebb3957e4  (HERE of the check_d4_*.py scripts)
    std::string G4;          // G/D4                                      (HERE of reconstruct.py)
    std::string prior;       // work/completed/2026-11-25-checkpoint8-verification (PRIOR / A / P)
    std::string tree;        // prior/input
    std::string cont;        // tree/continuation_20261124/D4   (reconstruct.D4, CENSUS)
    std::string base;        // tree/optimization_20261124/D4   (reconstruct.BASE)
    std::string fresh;       // prior/d4/fresh
    std::string slack;       // work/completed/2026-11-24-optimization-audit/d4resume/proof
};

// The package root: the first ancestor of the running binary that holds verify/graph.
const Paths& paths();

}  // namespace d4g
