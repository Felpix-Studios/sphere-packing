// Mirrors verify/assemble.py: fail-closed assembly of the D4 upper bound from one verification
// run. The functions that link_base.py imports from it (require, check_log, typed_level, radial,
// the radii) are exported here.
#pragma once
#include <array>
#include <string>
#include <tuple>
#include <vector>

#include "arbx.hpp"
#include "json.hpp"
#include "rational.hpp"

namespace d4::assemble {

using py::Arb;
using py::Q;

// Constants of assemble.py
Q CLAIMED_DENSITY();
Q R_N();      // near shell N = [2, R_N]
Q R_1();      // threshold for d_25; W1 = [R_N, R_1]
Q R_2();      // nu = number of centres within R_2; W3 = [R_N, R_2]
Q D_STAR();   // slightly above sqrt 6
constexpr int G25W_A_FIRST = 15, G25W_A_LAST = 25;     // range(15, 26)
constexpr int F27B_A_FIRST = 0, F27B_A_LAST = 26;      // range(0, 27)

// require(cond, msg): print "FAIL: msg", SystemExit(1)
inline void require(bool cond, const std::string& msg);

js::Value load_json(const std::string& path, const js::Value* receipt = nullptr);
void check_log(const std::string& out, const std::string& name);
Q fr(const js::Value& x, const std::string& what);

Q typed_level(const std::string& out, const std::string& data, const std::string& fam, int a, long M, const Q& hi_outer);

struct Radial {
    Q theta, t;
    std::vector<Q> ms;
};
struct IntervalSpec {
    Q lo, hi;
    std::string alpha;
};
Radial radial(const std::string& out, const std::string& data, const std::string& name, bool theta_one, const Q& dmax,
              const std::vector<IntervalSpec>& intervals);

// main of assemble.py. package_root: the folder that holds data/ (HERE.parent in the Python).
int main_assemble(int argc, char** argv, const std::string& package_root);

}  // namespace d4::assemble

#include "d4common.hpp"

namespace d4::assemble {
inline void require(bool cond, const std::string& msg) {
    if (!cond) d4::fail(msg);
}
}  // namespace d4::assemble
