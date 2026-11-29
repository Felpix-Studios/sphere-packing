// frontier.audit() for steps 4 and 5.
//
// With D4_WITH_CENSUS the census replay of the graph port (d4g::frontier_audit, the C++ port of
// frontier.py) is called. Without it (test builds of this folder only) the function reads the
// shipped output of frontier.py (verify/graph/.../frontier.json, which step 7 requires to equal
// the fresh audit byte for byte) and prints a warning to stderr, so that a binary built without
// the census can never pass for a full replay.
#include <iostream>

#include "d4common.hpp"
#include "steps45.hpp"
#include "util.hpp"

#ifdef D4_WITH_CENSUS
#include "steps.hpp"
#endif

namespace d4::steps45 {

js::Value frontier_audit(const std::string& package_root) {
#ifdef D4_WITH_CENSUS
    (void)package_root;
    return d4g::frontier_audit();
#else
    std::cerr << "WARNING: test build without the census replay; frontier.audit() is read from the shipped frontier.json" << std::endl;
    Paths P = paths(package_root);
    return read_json(util::join(P.PRIOR, "frontier.json"));
#endif
}

}  // namespace d4::steps45
