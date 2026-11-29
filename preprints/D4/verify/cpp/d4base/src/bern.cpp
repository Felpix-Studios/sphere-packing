#include "bern.hpp"

#include <flint/fmpz.h>

#include <algorithm>
#include <cfenv>
#include <cmath>
#include <limits>

#include "pyerr.hpp"
#include "pynum.hpp"
#include "rational.hpp"

namespace d4::bern {

namespace {

const double INF = std::numeric_limits<double>::infinity();

// ---- np.errstate(over='raise', invalid='raise') emulation. Active only inside check_upper.
thread_local bool g_trap = false;

using TrapScope = d4::bern::ErrstateRaise;

// Called after the C++ operations that correspond to one NumPy ufunc call.
void chk(const char* op, bool overflow_only = false) {
    int flags = std::fetestexcept(overflow_only ? FE_OVERFLOW : (FE_OVERFLOW | FE_INVALID));
    std::feclearexcept(FE_ALL_EXCEPT);
    if (!g_trap) return;
    if (flags & FE_OVERFLOW) throw py::FloatingPointError(std::string("overflow encountered in ") + op);
    if (flags & FE_INVALID) throw py::FloatingPointError(std::string("invalid value encountered in ") + op);
}

// Clear the status flags before one NumPy-equivalent operation: flags raised by other C++ code (for
// example ordered comparisons with NaN, which NumPy never reports) must not count as that operation's.
inline void clr() { std::feclearexcept(FE_ALL_EXCEPT); }

size_t cube(int n) { return (size_t)(n + 1) * (size_t)(n + 1) * (size_t)(n + 1); }

}  // namespace

ErrstateRaise::ErrstateRaise() : previous_(g_trap) {
    g_trap = true;
    std::feclearexcept(FE_ALL_EXCEPT);
}
ErrstateRaise::~ErrstateRaise() {
    g_trap = previous_;
    std::feclearexcept(FE_ALL_EXCEPT);
}

double up(double x) { return std::nextafter(x, INF); }

std::vector<double> elevation_matrix(int m, int n) {
    std::vector<double> E((size_t)(n + 1) * (size_t)(m + 1), 0.0);
    fmpz_t a, b, c, num;
    fmpz_init(a); fmpz_init(b); fmpz_init(c); fmpz_init(num);
    for (int i = 0; i <= n; i++)
        for (int j = 0; j <= m; j++)
            if (0 <= i - j && i - j <= n - m) {
                fmpz_bin_uiui(a, (ulong)m, (ulong)j);
                fmpz_bin_uiui(b, (ulong)(n - m), (ulong)(i - j));
                fmpz_bin_uiui(c, (ulong)n, (ulong)i);
                fmpz_mul(num, a, b);
                E[(size_t)i * (size_t)(m + 1) + (size_t)j] = py::fmpz_ratio_to_double(num, c);
            }
    fmpz_clear(a); fmpz_clear(b); fmpz_clear(c); fmpz_clear(num);
    return E;
}

// ---------------------------------------------------------------- split
void split(const std::vector<double>& B, size_t N, const std::array<int, 3>& dims, int ax,
           bool rigorous, std::vector<double>& left, std::vector<double>& right, bool trap) {
    TrapScope scope;
    g_trap = trap;
    const size_t d0 = (size_t)dims[0], d1 = (size_t)dims[1], d2 = (size_t)dims[2];
    const size_t per_box = d0 * d1 * d2;
    const size_t stride[3] = {d1 * d2, d2, 1};
    const size_t len = (size_t)dims[ax];
    const size_t st = stride[ax];
    const size_t n = len - 1;
    std::vector<double> b = B;     // working copy, updated in place like the Python
    left.assign(B.size(), 0.0);
    right.assign(B.size(), 0.0);
    // line bases: every (box, index on the two other axes)
    std::vector<size_t> bases;
    for (size_t box = 0; box < N; box++)
        for (size_t i0 = 0; i0 < (ax == 0 ? 1 : d0); i0++)
            for (size_t i1 = 0; i1 < (ax == 1 ? 1 : d1); i1++)
                for (size_t i2 = 0; i2 < (ax == 2 ? 1 : d2); i2++)
                    bases.push_back(box * per_box + i0 * stride[0] + i1 * stride[1] + i2 * stride[2]);
    for (size_t base : bases) {
        left[base] = b[base];
        right[base + n * st] = b[base + n * st];
    }
    std::vector<double> t(bases.size() * len);
    for (size_t r = 1; r <= n; r++) {
        const size_t m = n - r + 1;   // number of averaged pairs
        clr();
        for (size_t li = 0; li < bases.size(); li++)
            for (size_t j = 0; j < m; j++) t[li * len + j] = b[bases[li] + j * st] + b[bases[li] + (j + 1) * st];
        chk("add");
        if (rigorous) {
            clr();
            for (size_t li = 0; li < bases.size(); li++)
                for (size_t j = 0; j < m; j++) t[li * len + j] = up(t[li * len + j]);
            chk("nextafter");
        }
        clr();
        for (size_t li = 0; li < bases.size(); li++)
            for (size_t j = 0; j < m; j++) t[li * len + j] = t[li * len + j] * 0.5;
        chk("multiply");
        if (rigorous) {
            clr();
            for (size_t li = 0; li < bases.size(); li++)
                for (size_t j = 0; j < m; j++) t[li * len + j] = up(t[li * len + j]);
            chk("nextafter");
        }
        for (size_t li = 0; li < bases.size(); li++)
            for (size_t j = 0; j < m; j++) b[bases[li] + j * st] = t[li * len + j];
        for (size_t li = 0; li < bases.size(); li++) {
            left[bases[li] + r * st] = b[bases[li]];
            right[bases[li] + (n - r) * st] = b[bases[li] + (n - r) * st];
        }
    }
}

// ---------------------------------------------------------------- Gram determinant
std::vector<double> det_bern(const std::vector<double>& lo, const std::vector<double>& hi, size_t N, int n,
                             bool rigorous) {
    const size_t S = cube(n);
    const size_t m = (size_t)n + 1;
    std::vector<double> E = elevation_matrix(2, n);          // (n+1) x 3
    std::vector<double> out(N * S);
    std::vector<double> cur, nxt;
    for (size_t box = 0; box < N; box++) {
        double L[3][3], Q[3][3];
        clr();
        for (int c = 0; c < 3; c++) {
            double l = lo[box * 3 + (size_t)c], h = hi[box * 3 + (size_t)c];
            double mid = (l + h) * 0.5;
            L[c][0] = l; L[c][1] = mid; L[c][2] = h;
            Q[c][0] = l * l; Q[c][1] = l * h; Q[c][2] = h * h;
        }
        chk("multiply");
        clr();
        cur.assign(27, 0.0);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++)
                for (int k = 0; k < 3; k++)
                    cur[(size_t)(i * 9 + j * 3 + k)] =
                        1.0 + 2.0 * L[0][i] * L[1][j] * L[2][k] - Q[0][i] - Q[1][j] - Q[2][k];
        chk("add");
        size_t dim[3] = {3, 3, 3};
        for (int ax = 0; ax < 3; ax++) {
            size_t nd[3] = {dim[0], dim[1], dim[2]};
            nd[ax] = m;
            nxt.assign(nd[0] * nd[1] * nd[2], 0.0);
            for (size_t i0 = 0; i0 < nd[0]; i0++)
                for (size_t i1 = 0; i1 < nd[1]; i1++)
                    for (size_t i2 = 0; i2 < nd[2]; i2++) {
                        size_t idx[3] = {i0, i1, i2};
                        size_t pos = idx[ax];
                        auto src = [&](size_t jj) {
                            size_t s[3] = {i0, i1, i2};
                            s[ax] = jj;
                            return cur[(s[0] * dim[1] + s[1]) * dim[2] + s[2]];
                        };
                        double acc = src(0) * E[pos * 3 + 0];
                        acc = std::fma(src(1), E[pos * 3 + 1], acc);
                        acc = std::fma(src(2), E[pos * 3 + 2], acc);
                        nxt[(i0 * nd[1] + i1) * nd[2] + i2] = acc;
                    }
            cur.swap(nxt);
            dim[0] = nd[0]; dim[1] = nd[1]; dim[2] = nd[2];
        }
        clr();
        if (rigorous)
            for (size_t i = 0; i < S; i++) out[box * S + i] = cur[i] + DET_SLACK;
        else
            for (size_t i = 0; i < S; i++) out[box * S + i] = cur[i];
        chk("add");
    }
    return out;
}

// ---------------------------------------------------------------- bounds on boxes
namespace {

bool all_finite(const std::vector<double>& v) {
    for (double x : v)
        if (!std::isfinite(x)) return false;
    return true;
}

size_t argmax_first(const double* v, size_t n) {
    size_t best = 0;
    for (size_t i = 1; i < n; i++)
        if (v[i] > v[best]) best = i;
    return best;
}

}  // namespace

BoxBounds box_bounds(const std::vector<double>& l, const std::vector<double>& h, const std::vector<double>& B,
                     size_t N, int n, bool rigorous, double thr, int nmu, double scale, const Hooks* hooks) {
    const size_t S = cube(n);
    BoxBounds res;
    res.feas.assign(N, 1);
    res.ub.assign(N, 0.0);
    res.dmin.assign(N, 0.0);
    for (size_t b = 0; b < N; b++) {
        double mx = B[b * S];
        for (size_t i = 1; i < S; i++)
            if (B[b * S + i] > mx) mx = B[b * S + i];
        res.ub[b] = mx;
    }
    if (n < 2) return res;
    std::vector<double> D = (hooks && hooks->det_bern) ? hooks->det_bern(l, h, N, n, rigorous)
                                                       : det_bern(l, h, N, n, rigorous);
    if (rigorous && !all_finite(D)) throw py::FloatingPointError("nonfinite Gram determinant coefficient");
    for (size_t b = 0; b < N; b++) {
        const double* fd = &D[b * S];
        double dmax = fd[0], dmn = fd[0];
        for (size_t i = 1; i < S; i++) {
            if (fd[i] > dmax) dmax = fd[i];
            if (fd[i] < dmn) dmn = fd[i];
        }
        bool feas = dmax >= 0;
        res.feas[b] = feas;
        res.dmin[b] = dmn;
        bool need = feas && (dmn < 0) && (res.ub[b] > thr);
        if (!need) continue;
        // multiplier bound: f <= max_i (B_i + mu D_i) on the feasible part, for any mu >= 0.
        const double* fb = &B[b * S];
        double cur = res.ub[b];
        size_t jlo = argmax_first(fb, S);
        size_t jhi = argmax_first(fd, S);
        double mlo = 0.0, mhi = 1e6 * scale;
        bool active = fd[jlo] < 0;
        std::vector<double> product(S), v(S);
        for (int it = 0; it < nmu; it++) {
            if (!active) break;
            double blo = fb[jlo], dlo = fd[jlo], bhi = fb[jhi], dhi = fd[jhi];
            clr();
            double den = dhi - dlo;
            chk("subtract");
            // inside np.errstate(divide='ignore', invalid='ignore'): only overflow raises
            clr();
            double diff = blo - bhi;
            chk("subtract", true);
            clr();
            double quot = diff / den;
            chk("true_divide", true);
            clr();
            double msum = mlo + mhi;
            chk("add", true);
            clr();
            double mmid = 0.5 * msum;
            chk("multiply", true);
            double mu = den > 0 ? quot : mmid;
            bool bad = !std::isfinite(mu) || mu <= mlo || mu >= mhi;
            clr();
            double msum2 = mlo + mhi;
            chk("add");
            clr();
            double mmid2 = 0.5 * msum2;
            chk("multiply");
            mu = bad ? mmid2 : mu;
            mu = active ? mu : 0.0;
            if (rigorous && (!std::isfinite(mu) || mu < 0)) throw py::FloatingPointError("nonfinite or negative selected multiplier");
            clr();
            for (size_t i = 0; i < S; i++) product[i] = mu * fd[i];
            chk("multiply");
            clr();
            for (size_t i = 0; i < S; i++) v[i] = fb[i] + product[i];
            chk("add");
            size_t j = argmax_first(v.data(), S);
            double val;
            if (rigorous) {
                std::vector<double> t1(S), t2(S);
                clr();
                for (size_t i = 0; i < S; i++) t1[i] = up(product[i]);
                chk("nextafter");
                clr();
                for (size_t i = 0; i < S; i++) t2[i] = fb[i] + t1[i];
                chk("add");
                clr();
                for (size_t i = 0; i < S; i++) t2[i] = up(t2[i]);
                chk("nextafter");
                val = t2[0];
                for (size_t i = 1; i < S; i++)
                    if (t2[i] > val) val = t2[i];
            } else {
                val = v[j];
            }
            if (active) cur = (std::isnan(cur) || std::isnan(val)) ? std::numeric_limits<double>::quiet_NaN() : (val < cur ? val : cur);
            double slope = fd[j];
            bool pos = slope > 0;
            bool upd_hi = active && pos, upd_lo = active && !pos;
            if (upd_hi) { mhi = mu; jhi = j; }
            if (upd_lo) { mlo = mu; jlo = j; }
            size_t sel = pos ? jlo : jhi;
            active = (active && j != sel && slope != 0 && !(j == jhi || j == jlo)) || (active && bad);
        }
        res.ub[b] = cur;
    }
    return res;
}

bool exact_midpoints(const std::vector<double>& lo, const std::vector<double>& hi, std::vector<double>& half) {
    half.assign(lo.size(), 0.0);
    bool bad = false;
    for (size_t i = 0; i < lo.size(); i++) {
        double total = lo[i] + hi[i];
        double recovered = total - lo[i];
        double residual = (lo[i] - (total - recovered)) + (hi[i] - recovered);
        double hf = total * 0.5;
        half[i] = hf;
        if (residual != 0 || hf + hf != total || hf <= lo[i] || hf >= hi[i]) bad = true;
    }
    return !bad;
}

// ---------------------------------------------------------------- check_upper
namespace {

struct Chunk {
    std::vector<double> l, h, B;   // N x 3, N x 3, N x S
    size_t N() const { return l.size() / 3; }
};

}  // namespace

CheckResult check_upper(const std::vector<double>& root_bern, const std::array<long, 3>& shape,
                        const std::array<std::array<double, 2>, 3>& box, double target, const std::string& sym,
                        long max_boxes, double min_width, size_t batch, int nmu, const Hooks* hooks) {
    bool box_finite = true;
    for (const auto& r : box)
        for (double x : r)
            if (!std::isfinite(x)) box_finite = false;
    if (!std::isfinite(target) || !box_finite || !all_finite(root_bern)) return {false, 0, "nonfinite triple input"};
    for (const auto& r : box)
        if (r[0] < -1 || r[1] > 1 || r[0] >= r[1]) return {false, 0, "invalid triple correlation box"};
    if (!(0 < shape[0] && shape[0] == shape[1] && shape[1] == shape[2])) return {false, 0, "invalid triple tensor shape"};
    if (sym != "" && sym != "all") return {false, 0, "unknown triple symmetry"};
    const int n = (int)shape[0] - 1;
    const size_t S = cube(n);
    const size_t side = (size_t)n + 1;
    if (sym == "all") {
        bool cubebox = true;
        for (int c = 1; c < 3; c++)
            if (box[(size_t)c][0] != box[0][0] || box[(size_t)c][1] != box[0][1]) cubebox = false;
        bool symmetric = true;
        for (size_t i = 0; i < side && symmetric; i++)
            for (size_t j = 0; j < side && symmetric; j++)
                for (size_t k = 0; k < side; k++) {
                    double a = root_bern[(i * side + j) * side + k];
                    if (a != root_bern[(j * side + i) * side + k] || a != root_bern[(i * side + k) * side + j]) {
                        symmetric = false;
                        break;
                    }
                }
        if (!cubebox || !symmetric) return {false, 0, "triple symmetry requires a cube and a symmetric upper tensor"};
    }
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
    long nboxes = 0;
    while (!stack.empty()) {
        Chunk cur = std::move(stack.back());
        stack.pop_back();
        const size_t N = cur.N();
        nboxes += (long)N;
        if (nboxes > max_boxes) return {false, nboxes, "more than " + std::to_string(max_boxes) + " boxes"};
        if (!all_finite(cur.B)) return {false, nboxes, "nonfinite subdivided triple tensor"};
        BoxBounds bb;
        try {
            TrapScope scope;
            if (hooks && hooks->box_bounds)
                bb = hooks->box_bounds(cur.l, cur.h, cur.B, N, n, true, target, nmu, scale);
            else
                bb = box_bounds(cur.l, cur.h, cur.B, N, n, true, target, nmu, scale, hooks);
        } catch (const py::FloatingPointError& exc) {
            return {false, nboxes, std::string("nonfinite triple arithmetic: ") + exc.what()};
        }
        if (!all_finite(bb.ub) || !all_finite(bb.dmin)) return {false, nboxes, "nonfinite triple bound"};
        std::vector<size_t> keep;
        for (size_t i = 0; i < N; i++) {
            bool k = bb.feas[i] && bb.ub[i] > target;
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
        for (size_t i = 0; i < K; i++) {
            double w[3];
            for (int c = 0; c < 3; c++) w[c] = kept.h[i * 3 + (size_t)c] - kept.l[i * 3 + (size_t)c];
            double wmax = std::max(w[0], std::max(w[1], w[2]));
            if (wmax < min_width) return {false, nboxes, "the bound exceeds the target on a box of minimal width"};
            axis[i] = w[0] == wmax ? 0 : (w[1] == wmax ? 1 : 2);
        }
        Chunk all;
        for (int a = 0; a < 3; a++) {
            std::vector<size_t> sel;
            for (size_t i = 0; i < K; i++)
                if (axis[i] == a) sel.push_back(i);
            if (sel.empty()) continue;
            Chunk grp;
            std::vector<double> lo_a, hi_a;
            for (size_t i : sel) {
                for (int c = 0; c < 3; c++) grp.l.push_back(kept.l[i * 3 + (size_t)c]);
                for (int c = 0; c < 3; c++) grp.h.push_back(kept.h[i * 3 + (size_t)c]);
                grp.B.insert(grp.B.end(), kept.B.begin() + (long)(i * S), kept.B.begin() + (long)((i + 1) * S));
                lo_a.push_back(kept.l[i * 3 + (size_t)a]);
                hi_a.push_back(kept.h[i * 3 + (size_t)a]);
            }
            std::vector<double> mid;
            if (!exact_midpoints(lo_a, hi_a, mid)) return {false, nboxes, "inexact triple midpoint"};
            std::vector<double> left, right;
            try {
                split(grp.B, sel.size(), {n + 1, n + 1, n + 1}, a, true, left, right, true);
            } catch (const py::FloatingPointError& exc) {
                return {false, nboxes, std::string("nonfinite triple subdivision: ") + exc.what()};
            }
            // left children: [ll, h with axis a = mid]; right children: [l with axis a = mid, hh]
            Chunk lc, rc;
            lc.l = grp.l; lc.h = grp.h; lc.B = std::move(left);
            rc.l = grp.l; rc.h = grp.h; rc.B = std::move(right);
            for (size_t i = 0; i < sel.size(); i++) {
                lc.h[i * 3 + (size_t)a] = mid[i];
                rc.l[i * 3 + (size_t)a] = mid[i];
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
    return {true, nboxes, ""};
}

}  // namespace d4::bern
