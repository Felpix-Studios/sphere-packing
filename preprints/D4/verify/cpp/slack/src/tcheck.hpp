// The triple (T) checker of the stages: the legacy bern.check_upper of the source tree with the hardened public
// box_bounds and split behind it (rounding.instrument), a per-box threshold hook (all_edges.run_t_checker rewrites
// `keep = feas & (ub > target)` into `keep = feas & (ub > local_threshold(l, h))`) and the failed-box record.
#pragma once
#include <array>
#include <functional>
#include <string>
#include <vector>

#include "rational.hpp"

namespace d4s::tcheck {

using py::Q;

// rounding.instrument() counters
struct Counts {
    long boxes = 0, gram_drops = 0, splits = 0;
};

// local_threshold(l, h): one threshold per box; l, h are N x 3 row-major
using OnBox = std::function<std::vector<double>(const std::vector<double>& lows, const std::vector<double>& highs, size_t n)>;

struct Result {
    bool ok = false;
    long nboxes = 0;
    std::string reason;
    // the first box of minimal width that failed, as (Fr(lo), Fr(hi)) per coordinate; empty unless recorded
    std::vector<std::pair<Q, Q>> failed_box;
};

// legacy bern.check_upper(root_bern, box, target, sym=None, max_boxes, min_width, batch, nmu) with instrument() active.
// shape is the (n+1)^3 shape of root_bern (row-major). `on_box` null: keep = feas & (ub > target).
// `record_failure` true: fill Result::failed_box like run_t_checker's record_fail.
// Python exceptions of the wrappers (must(...) failures, FloatingPointError) propagate as C++ exceptions.
Result check_upper(const std::vector<double>& root_bern, const std::array<long, 3>& shape, const std::array<std::array<double, 2>, 3>& box, double target,
                   const std::string& sym, long max_boxes, double min_width, size_t batch, int nmu, const OnBox* on_box, bool record_failure,
                   Counts* counts);

// all_edges.local_threshold's inner on_box: threshold minus outward angular floors, rows = [(axis, [(lo, hi, extra)])]
struct FloorRow {
    int axis;
    std::vector<std::array<double, 3>> table;
};
OnBox make_on_box(double threshold, const std::vector<FloorRow>& rows);

}  // namespace d4s::tcheck
