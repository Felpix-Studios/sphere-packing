// Mirrors verify/truncated_cell/bern.py: Bernstein bounds for a trivariate polynomial on the
// Gram-feasible part of a box, in binary64 with upward-rounded proof operations. check_upper is
// the entry point the verification uses.
//
// NumPy parts and how they are reproduced:
//   * elementwise + - * and np.nextafter are IEEE operations, done in the same order;
//   * np.tensordot (BLAS dgemm) in det_bern is done as acc = D0*E0; acc = fma(D1,E1,acc);
//     acc = fma(D2,E2,acc), which equals NumPy's result bit for bit on this machine (checked by
//     tests/diff_bern); the proof only needs an enclosure, see the det_bern docstring;
//   * np.errstate(over='raise', invalid='raise') is emulated by the floating-point status flags.
#pragma once
#include <array>
#include <functional>
#include <string>
#include <vector>

namespace d4::bern {

constexpr double DET_SLACK = 1e-12;
constexpr double DEFAULT_MIN_WIDTH = 0x1p-26;          // 2.0 ** -26

double up(double x);                                   // np.nextafter(x, inf)

// np.errstate(over='raise', invalid='raise') for the scope of the object (box_bounds, split with
// trap = true and check_upper use it; tests use it to compare the raising behaviour).
class ErrstateRaise {
public:
    ErrstateRaise();
    ~ErrstateRaise();
    ErrstateRaise(const ErrstateRaise&) = delete;
    ErrstateRaise& operator=(const ErrstateRaise&) = delete;
private:
    bool previous_;
};

// E (n+1) x (m+1), row-major: Bernstein degree elevation m -> n
std::vector<double> elevation_matrix(int m, int n);

struct BoxBounds {
    std::vector<char> feas;
    std::vector<double> ub;
    std::vector<double> dmin;
};

// Test hooks that stand in for unittest.mock.patch.object(bern, 'det_bern' / 'box_bounds').
struct Hooks {
    std::function<std::vector<double>(const std::vector<double>&, const std::vector<double>&, size_t, int, bool)> det_bern;
    std::function<BoxBounds(const std::vector<double>&, const std::vector<double>&, const std::vector<double>&, size_t,
                            int, bool, double, int, double)> box_bounds;
};

// de Casteljau midpoint split of a batch of Bernstein tensors with shape (N, d0, d1, d2) along
// axis ax (0..2). With trap = true it raises py::FloatingPointError where NumPy would under
// np.errstate(over='raise', invalid='raise').
void split(const std::vector<double>& B, size_t N, const std::array<int, 3>& dims, int ax, bool rigorous,
           std::vector<double>& left, std::vector<double>& right, bool trap = false);

// Bernstein coefficients (degree n per variable, (n+1)^3 per box, row-major) of the Gram
// determinant on N boxes lo, hi (each N x 3).
std::vector<double> det_bern(const std::vector<double>& lo, const std::vector<double>& hi, size_t N, int n,
                             bool rigorous);

// l, h: N x 3; B: N x (n+1)^3. hooks may replace det_bern.
BoxBounds box_bounds(const std::vector<double>& l, const std::vector<double>& h, const std::vector<double>& B,
                     size_t N, int n, bool rigorous, double thr, int nmu, double scale,
                     const Hooks* hooks = nullptr);

// Representable interior half-splits, or false if any split would round.
bool exact_midpoints(const std::vector<double>& lo, const std::vector<double>& hi, std::vector<double>& half);

struct CheckResult {
    bool ok;
    long nboxes;
    std::string reason;
};

// root_bern: row-major tensor with the given shape; box: three intervals (lo, hi).
// sym: "" for None, "all" for the permutation-symmetric cube case; anything else is rejected.
CheckResult check_upper(const std::vector<double>& root_bern, const std::array<long, 3>& shape,
                        const std::array<std::array<double, 2>, 3>& box, double target, const std::string& sym = "",
                        long max_boxes = 6000000, double min_width = DEFAULT_MIN_WIDTH, size_t batch = 2000,
                        int nmu = 24, const Hooks* hooks = nullptr);

}  // namespace d4::bern
