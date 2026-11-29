// Dense 3-D binary64 tensors in C order, the shape of the NumPy arrays the checkers use.
// Only the logical values matter for the results: NumPy's views from moveaxis/flip are
// replaced by index arithmetic, and every elementwise operation is the same IEEE operation
// in the same order.
#pragma once
#include <cstddef>
#include <string>
#include <vector>

namespace py {

struct T3 {
    int n[3] = {0, 0, 0};
    std::vector<double> a;

    T3() = default;
    T3(int n0, int n1, int n2) : a((size_t)n0 * n1 * n2, 0.0) { n[0] = n0; n[1] = n1; n[2] = n2; }
    size_t index(int i, int j, int k) const { return ((size_t)i * n[1] + j) * n[2] + k; }
    double& operator()(int i, int j, int k) { return a[index(i, j, k)]; }
    double operator()(int i, int j, int k) const { return a[index(i, j, k)]; }
    int min_shape() const { int m = n[0]; if (n[1] < m) m = n[1]; if (n[2] < m) m = n[2]; return m; }
    size_t size() const { return a.size(); }
    // B.tobytes(): C-order bytes of the logical array.
    std::string bytes() const { return std::string(reinterpret_cast<const char*>(a.data()), a.size() * sizeof(double)); }
    // Stride of `axis` and the list of fiber starts along it, for axis-wise loops.
    size_t stride(int axis) const { return axis == 0 ? (size_t)n[1] * n[2] : axis == 1 ? (size_t)n[2] : 1; }
    std::vector<size_t> fibers(int axis) const {
        std::vector<size_t> out;
        int o1 = axis == 0 ? 1 : 0, o2 = axis == 2 ? 1 : 2;
        for (int i = 0; i < n[o1]; i++)
            for (int j = 0; j < n[o2]; j++) {
                int idx[3] = {0, 0, 0};
                idx[o1] = i;
                idx[o2] = j;
                out.push_back(index(idx[0], idx[1], idx[2]));
            }
        return out;
    }
};

}  // namespace py

#include "rational.hpp"

namespace py {

using Poly = std::vector<Q>;
using Matrix = std::vector<std::vector<Q>>;
using Block = std::vector<Matrix>;

struct QT3 {  // exact 3-D monomial tensor C[p][q][r]
    int n[3] = {0, 0, 0};
    std::vector<Q> a;
    QT3() = default;
    QT3(int n0, int n1, int n2) : a((size_t)n0 * n1 * n2, Q(0L)) { n[0] = n0; n[1] = n1; n[2] = n2; }
    Q& operator()(int i, int j, int k) { return a[((size_t)i * n[1] + j) * n[2] + k]; }
    const Q& operator()(int i, int j, int k) const { return a[((size_t)i * n[1] + j) * n[2] + k]; }
};

}  // namespace py
