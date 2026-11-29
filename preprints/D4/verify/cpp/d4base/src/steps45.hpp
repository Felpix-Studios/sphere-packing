// Steps 4 and 5 of verify/run_all.py: verify/graph/work/active/g-a74ebb3957e4/check_d4_target.py
// and current_d4.py, with the pieces they import: D4/coverage.py (the receipt checks) and the
// data readers of current_d4.py. frontier.audit() is the census replay of the graph port.
#pragma once
#include <string>
#include <vector>

#include "arbx.hpp"
#include "json.hpp"
#include "rational.hpp"

namespace d4::steps45 {

using py::Arb;
using py::Q;

// Paths of the package copy of the research tree
struct Paths {
    std::string G;        // verify/graph/work/active/g-a74ebb3957e4        (current_d4.HERE)
    std::string D4;       // G/D4                                           (coverage.HERE)
    std::string PRIOR;    // verify/graph/work/completed/2026-11-25-checkpoint8-verification
};
Paths paths(const std::string& package_root);

js::Value read_json(const std::string& path);                 // json.loads(path.read_bytes())

// profile(row): (E, W, T, *degrees); ValueError on invalid graph statistics
using Profile = std::vector<long long>;
Profile profile(const js::Value& row);

// coverage.result(): the status of the replayed exclusion receipts
js::Value coverage_result(const Paths& p);

// frontier.audit(): implemented in frontier_link.cpp
js::Value frontier_audit(const std::string& package_root);

// str(Fraction) read back as an Arb: arb(fmpq(str(value)))
Arb ball(const Q& value);
// (x * 10**15).ceil().unique_fmpz(): true and the integer (as decimal text) when the ball holds
// exactly one integer
bool unique_ceiling(const Arb& x, std::string& integer_text);

int main_check_d4_target(int argc, char** argv, const std::string& package_root);
int main_current_d4(int argc, char** argv, const std::string& package_root);

}  // namespace d4::steps45
