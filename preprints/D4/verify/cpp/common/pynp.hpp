// NumPy routines the controls call, with NumPy's operation order, for contiguous float64 data.
//   pynp::linspace(start, stop, num)  == np.linspace(start, stop, num)   (num >= 2, endpoint=True)
//   pynp::sum(values)                 == float(np.sum(values))           (pairwise summation)
// Checked bit for bit against NumPy results recorded in tests/data/common_cases.json (common_selftest).
#pragma once
#include <cstddef>
#include <vector>

namespace pynp {

// np.linspace: y = arange(num) * step + start, last element set to stop; when step == 0
// NumPy computes (arange / div) * delta instead.
inline std::vector<double> linspace(double start, double stop, long num) {
    std::vector<double> y((size_t)num);
    const double div = (double)(num - 1);
    const double delta = stop - start;
    const double step = delta / div;
    for (long i = 0; i < num; i++) y[(size_t)i] = step == 0 ? ((double)i / div) * delta : (double)i * step;
    for (long i = 0; i < num; i++) y[(size_t)i] += start;
    if (num > 1) y[(size_t)num - 1] = stop;
    return y;
}

// DOUBLE_pairwise_sum of numpy/core/src/umath/loops_utils.h.src (block size 128, 8 accumulators).
inline double pairwise_sum(const double* a, size_t n) {
    if (n < 8) {
        double res = -0.0;
        for (size_t i = 0; i < n; i++) res += a[i];
        return res;
    }
    if (n <= 128) {
        double r[8];
        for (int j = 0; j < 8; j++) r[j] = a[j];
        size_t i;
        for (i = 8; i < n - (n % 8); i += 8)
            for (int j = 0; j < 8; j++) r[j] += a[i + j];
        double res = ((r[0] + r[1]) + (r[2] + r[3])) + ((r[4] + r[5]) + (r[6] + r[7]));
        for (; i < n; i++) res += a[i];
        return res;
    }
    size_t n2 = n / 2;
    n2 -= n2 % 8;
    return pairwise_sum(a, n2) + pairwise_sum(a + n2, n - n2);
}

// np.sum over a 1-D contiguous float64 array: the reduction starts from the identity +0.0 and adds the
// pairwise sum of all elements (so a sum of negative zeros is +0.0, as in NumPy 2.5).
inline double sum(const std::vector<double>& v) { return 0.0 + pairwise_sum(v.data(), v.size()); }

}  // namespace pynp
