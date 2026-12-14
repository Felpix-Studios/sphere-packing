// Regression checks for the five-site radius and determinant interval interfaces.
#include "l5n/cover/c5u.hpp"
#include "l5n/thin/thin5.hpp"
#include <algorithm>
#include <cfenv>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstdlib>

thread_local unsigned scale_warning = 0;

static void require(bool ok, const char *what) {
    if (!ok) {
        std::fprintf(stderr, "FAIL_HELPERS5 %s\n", what);
        std::exit(1);
    }
}

int main() {
    require(std::fegetround() == FE_TONEAREST && !std::feclearexcept(FE_ALL_EXCEPT), "environment");
    double lo[10], hi[10];
    std::fill_n(lo, 10, 4.0);
    std::fill_n(hi, 10, 4.0 + 1.0/512);
    // Regular 4-simplex: R^2 = 8/5. Compute the greatest binary64 lower
    // bound by integer division in units of 2^-52.
    constexpr double bound = ((8ULL << 52) / 5) * 0x1p-52;
    require(l5n::r2_lower(lo) == bound, "regular simplex radius");
    lo[0] = 7.75;
    require(l5n::r2_lower(lo) > 1.9, "long edge radius");
    lo[0] = 4;

    auto *w = l5u::new_uwork();
    // The invalid count guard must precede every array access, even for
    // input coordinates. No arrays are supplied in these five calls.
    for (int n : {INT_MIN, -1, 0, 5, INT_MAX}) {
        l5u::uslabs(*w, n, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr, nullptr);
        require(!l5u::utest(*w, nullptr, nullptr, n, nullptr, nullptr, nullptr, nullptr), "interval count");
    }

    // The regular corner has Gram eigenvalues 10,2,2,2. Its determinant
    // 80 lies in every interval below, including two endpoint cases.
    const double a[4] = {80, 80-1./128, 80-1./256, 80-1./64};
    const double b[4] = {80+1./128, 80, 80+1./256, 80+1./64};
    double out[4][5], info[6];
    for (int n = 1; n <= 4; ++n) {
        require(l5u::utest(*w, lo, hi, n, a, b, out, info), "regular box");
        require(info[4] <= 80 && 80 <= info[5], "determinant range");
        for (int i = 0; i < n; ++i) {
            require(out[i][0] == 1, "valid interval");
            for (int j : {1, 3})
                require(std::isfinite(out[i][j]) && std::isfinite(out[i][j+1]) &&
                        out[i][j] <= out[i][j+1], "ordered bounds");
        }
    }
    // Malformed intervals cannot expose the previous score bounds.
    require(l5u::utest(*w, lo, hi, 1, a, a, out, info), "box with empty-width interval");
    require(out[0][0] == 0 && out[0][1] == -INFINITY && out[0][2] == INFINITY &&
            out[0][3] == -INFINITY && out[0][4] == INFINITY, "failed interval");

    require(!l5u::ubox(*w, lo, lo), "zero-width box");
    bool ok[4] = {true, true, true, true};
    double low[4]{}, high[4]{};
    l5u::uslabs(*w, 3, a, b, low, high, ok, nullptr, nullptr);
    for (int i = 0; i < 3; ++i)
        require(!ok[i] && low[i] == -INFINITY && high[i] == INFINITY, "failed box");
    require(ok[3] && low[3] == 0 && high[3] == 0, "inactive lane");
    l5u::free_uwork(w);
    require(!scale_warning && !std::fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW), "arithmetic");
    std::puts("PASS_HELPERS5 radius=8/5-down counts=1..4 rejected=5");
}
