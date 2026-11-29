#include "tcheck.hpp"

#include <algorithm>
#include <cmath>
#include <limits>

#include "bern.hpp"
#include "pyerr.hpp"
#include "pynum.hpp"
#include "slack.hpp"

namespace d4s::tcheck {

namespace {
const double INF = std::numeric_limits<double>::infinity();

bool all_finite(const std::vector<double>& v) {
    for (double x : v)
        if (!std::isfinite(x)) return false;
    return true;
}

struct Chunk {
    std::vector<double> l, h, B;   // N x 3, N x 3, N x S
    size_t N() const { return l.size() / 3; }
};
}  // namespace

Result check_upper(const std::vector<double>& root_bern, const std::array<long, 3>& shape, const std::array<std::array<double, 2>, 3>& box, double target,
                   const std::string& sym, long max_boxes, double min_width, size_t batch, int nmu, const OnBox* on_box, bool record_failure,
                   Counts* counts) {
    const int n = (int)shape[0] - 1;
    const size_t S = (size_t)(n + 1) * (size_t)(n + 1) * (size_t)(n + 1);
    if (root_bern.size() != S) throw py::ValueError("tensor does not have the stated shape");
    double amax_abs = 0.0;
    for (double x : root_bern) amax_abs = std::max(amax_abs, std::fabs(x));
    const double scale = d4::pymax(1e-300, amax_abs);
    std::vector<Chunk> stack;
    {
        Chunk root;
        for (int c = 0; c < 3; c++) root.l.push_back(box[(size_t)c][0]);
        for (int c = 0; c < 3; c++) root.h.push_back(box[(size_t)c][1]);
        root.B = root_bern;
        stack.push_back(std::move(root));
    }
    Result result;
    long nboxes = 0;
    while (!stack.empty()) {
        Chunk cur = std::move(stack.back());
        stack.pop_back();
        const size_t N = cur.N();
        nboxes += (long)N;
        if (nboxes > max_boxes) return {false, nboxes, "more than " + std::to_string(max_boxes) + " boxes", {}};
        // rounding.instrument bounds(): must(rigorous and finite tensor/target/scale and -1 <= lows, highs <= 1, lows < highs,
        // and every half-split of the boxes exact)
        bool valid = all_finite(cur.B) && std::isfinite(target) && std::isfinite(scale);
        for (size_t i = 0; valid && i < cur.l.size(); i++) valid = cur.l[i] >= -1 && cur.h[i] <= 1 && cur.l[i] < cur.h[i];
        std::vector<double> half;
        valid = valid && d4::bern::exact_midpoints(cur.l, cur.h, half);
        if (!valid) throw py::ValueError("invalid tensor, threshold or inexact physical split");
        d4::bern::BoxBounds bb;
        {
            d4::bern::ErrstateRaise raise;   // with np.errstate(over='raise', invalid='raise', under='ignore')
            bb = d4::bern::box_bounds(cur.l, cur.h, cur.B, N, n, true, target, nmu, scale);
        }
        if (!(all_finite(bb.ub) && all_finite(bb.dmin))) throw py::ValueError("nonfinite Gram or upper bound");
        if (counts) {
            counts->boxes += (long)N;
            for (size_t i = 0; i < N; i++)
                if (!bb.feas[i]) counts->gram_drops++;
        }
        std::vector<double> thresholds;
        if (on_box) thresholds = (*on_box)(cur.l, cur.h, N);
        std::vector<size_t> keep;
        for (size_t i = 0; i < N; i++) {
            bool k = bb.feas[i] && bb.ub[i] > (on_box ? thresholds[i] : target);
            if (sym == "all") k = k && (cur.l[i * 3 + 0] <= cur.h[i * 3 + 1]) && (cur.l[i * 3 + 1] <= cur.h[i * 3 + 2]);
            if (k) keep.push_back(i);
        }
        if (keep.empty()) continue;
        Chunk kept;
        for (size_t i : keep) {
            for (int c = 0; c < 3; c++) kept.l.push_back(cur.l[i * 3 + (size_t)c]);
            for (int c = 0; c < 3; c++) kept.h.push_back(cur.h[i * 3 + (size_t)c]);
            kept.B.insert(kept.B.end(), cur.B.begin() + (long)(i * S), cur.B.begin() + (long)((i + 1) * S));
        }
        const size_t K = kept.N();
        std::vector<int> axis(K);
        {
            bool failed = false;
            size_t first_bad = 0;
            for (size_t i = 0; i < K; i++) {
                double w[3];
                for (int c = 0; c < 3; c++) w[c] = kept.h[i * 3 + (size_t)c] - kept.l[i * 3 + (size_t)c];
                double wmax = std::max(w[0], std::max(w[1], w[2]));
                if (wmax < min_width && !failed) {
                    failed = true;
                    first_bad = i;
                }
                axis[i] = w[0] == wmax ? 0 : (w[1] == wmax ? 1 : 2);
            }
            if (failed) {
                Result r{false, nboxes, "the bound exceeds the target on a box of minimal width", {}};
                if (record_failure)
                    for (int c = 0; c < 3; c++)
                        r.failed_box.push_back({Q::from_double(kept.l[first_bad * 3 + (size_t)c]), Q::from_double(kept.h[first_bad * 3 + (size_t)c])});
                return r;
            }
        }
        Chunk all;
        for (int a = 0; a < 3; a++) {
            std::vector<size_t> sel;
            for (size_t i = 0; i < K; i++)
                if (axis[i] == a) sel.push_back(i);
            if (sel.empty()) continue;
            Chunk grp;
            for (size_t i : sel) {
                for (int c = 0; c < 3; c++) grp.l.push_back(kept.l[i * 3 + (size_t)c]);
                for (int c = 0; c < 3; c++) grp.h.push_back(kept.h[i * 3 + (size_t)c]);
                grp.B.insert(grp.B.end(), kept.B.begin() + (long)(i * S), kept.B.begin() + (long)((i + 1) * S));
            }
            std::vector<double> left, right;
            {
                d4::bern::ErrstateRaise raise;
                d4::bern::split(grp.B, sel.size(), {n + 1, n + 1, n + 1}, a, true, left, right, true);
            }
            if (!(all_finite(left) && all_finite(right))) throw py::ValueError("nonfinite children");
            if (counts) counts->splits += (long)sel.size();
            // m = (ll[:, a] + hh[:, a]) * 0.5
            Chunk lc, rc;
            lc.l = grp.l;
            lc.h = grp.h;
            lc.B = std::move(left);
            rc.l = grp.l;
            rc.h = grp.h;
            rc.B = std::move(right);
            for (size_t i = 0; i < sel.size(); i++) {
                double m = (grp.l[i * 3 + (size_t)a] + grp.h[i * 3 + (size_t)a]) * 0.5;
                lc.h[i * 3 + (size_t)a] = m;
                rc.l[i * 3 + (size_t)a] = m;
            }
            for (Chunk* c : {&lc, &rc}) {
                all.l.insert(all.l.end(), c->l.begin(), c->l.end());
                all.h.insert(all.h.end(), c->h.begin(), c->h.end());
                all.B.insert(all.B.end(), c->B.begin(), c->B.end());
            }
        }
        const size_t total = all.N();
        for (size_t i0 = 0; i0 < total; i0 += batch) {
            size_t i1 = std::min(total, i0 + batch);
            Chunk piece;
            piece.l.assign(all.l.begin() + (long)(i0 * 3), all.l.begin() + (long)(i1 * 3));
            piece.h.assign(all.h.begin() + (long)(i0 * 3), all.h.begin() + (long)(i1 * 3));
            piece.B.assign(all.B.begin() + (long)(i0 * S), all.B.begin() + (long)(i1 * S));
            stack.push_back(std::move(piece));
        }
    }
    result.ok = true;
    result.nboxes = nboxes;
    return result;
}

OnBox make_on_box(double threshold, const std::vector<FloorRow>& rows) {
    return [threshold, rows](const std::vector<double>& lows, const std::vector<double>& highs, size_t n) {
        std::vector<double> result(n, threshold);
        for (const FloorRow& row : rows) {
            std::vector<double> bound(n, INF);
            for (const auto& entry : row.table) {
                const double lo = entry[0], hi = entry[1], extra = entry[2];
                for (size_t i = 0; i < n; i++) {
                    bool touched = lows[i * 3 + (size_t)row.axis] < hi && highs[i * 3 + (size_t)row.axis] > lo;
                    if (touched) bound[i] = (extra < bound[i]) ? extra : bound[i];   // np.minimum(bound, extra, where=touched)
                }
            }
            for (size_t i = 0; i < n; i++)
                if (!std::isfinite(bound[i])) throw py::ValueError("an angle box escaped the certified slab table");
            for (size_t i = 0; i < n; i++) result[i] = std::nextafter(result[i] + bound[i], -INF);
        }
        return result;
    };
}

}  // namespace d4s::tcheck
