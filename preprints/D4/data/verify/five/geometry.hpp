// Independent Level 5 geometry. All coordinates are squared lengths times 512.
// See notes.md for derivations and integer bounds.
#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace exact {
using I = std::int64_t;
using U = std::uint32_t;
using Wide = __uint128_t;
constexpr int edges = 10;
constexpr int unit = 512;
using Point = std::array<int, edges>;
struct Box {
    Point lo{}, hi{};

    int widest() const {
        int j = 0;
        for (int i = 1; i < edges; ++i)
            if (hi[i] - lo[i] > hi[j] - lo[j]) j = i;
        return j;
    }

    std::pair<Box, Box> split(int j) const {
        int w = hi[j] - lo[j];
        if (w < 2 || w % 2) throw std::runtime_error("split past the 1/512 grid");
        Box left = *this, right = *this;
        left.hi[j] = right.lo[j] = lo[j] + w / 2;
        return {left, right};
    }

    Wide volume() const {
        Wide result = 1;
        for (int i = 0; i < edges; ++i) result *= unsigned(hi[i] - lo[i]);
        return result;
    }

    // D01 largest, D23 >= D24 >= D34, sum from 0 >= sum from 1.
    // Strict comparisons preserve every tie.
    bool misses_representatives() const {
        return hi[0] < *std::max_element(lo.begin(), lo.end()) ||
               hi[7] < lo[8] || hi[7] < lo[9] || hi[8] < lo[9] ||
               hi[1] + hi[2] + hi[3] < lo[4] + lo[5] + lo[6];
    }

    bool empty_by_gram() const {
        int a[5][5];
        int k = 0;
        for (int i = 0; i < 5; ++i) {
            a[i][i] = 4 * unit;
            for (int j = i+1; j < 5; ++j)
                a[i][j] = a[j][i] = 4 * unit - lo[k++];
        }
        // minor[m] uses the first popcount(m) rows and the indicated columns.
        // Expand the last row from right to left. Max absolute sum 120 * 2048^5.
        I minor[32] = {1};
        for (unsigned m = 1; m < 32; ++m) {
            int i = std::popcount(m)-1, sign = 1;
            for (unsigned bits = m; bits;) {
                int j = std::bit_width(bits) - 1;
                minor[m] += sign * a[i][j] * minor[m ^ (1u << j)];
                sign = -sign;
                bits ^= 1u << j;
            }
            if ((m & (m+1)) == 0 && minor[m] <= 0) return true;
        }
        return false;
    }
};

// P is det G, with G the Gram matrix of the four edges from vertex 0.
// Q = 2^44 P is minus the Cayley-Menger determinant on lengths squared
// times 1024. Expand its 265 nonzero permutation products just once.
struct Enclosure {
    I lo = 0, hi = 0;
    void add(I v, U powers) {
        constexpr U odd_bits = ((1u << (3 * edges)) - 1u) / 7u;
        if (!powers) {
            lo += v;
            hi += v;
        } else if (powers & odd_bits) {
            lo -= std::abs(v);
            hi += std::abs(v);
        } else {
            lo += std::min(I(0),v);
            hi += std::max(I(0),v);
        }
    }
};
struct Bounds {
    Enclosure value, derivative;
};
class DeterminantRange {
    struct Product { unsigned previous, edge; U powers; };
    struct Term { unsigned variable, center; int weight; };
    std::vector<Product> products;
    std::vector<Term> terms;
    static constexpr unsigned capacity = 1001; // monomials of degree <= 4

public:
    DeterminantRange() {
        // Each monomial key has one 3-bit multiplicity per edge.
        U edge[6][6]{};
        int k = 0;
        for (int i = 1; i < 6; ++i)
            for (int j = i+1; j < 6; ++j)
                edge[i][j] = edge[j][i] = 1u << (3 * k++);
        std::map<std::pair<U, U>, int> expansion;
        std::array<int,6> p = {0,1,2,3,4,5};
        do {
            bool zero = false;
            int weight = -1, n = 0;
            U factor[4];
            for (int i = 0; i < 6; ++i) {
                if (p[i] == i) { zero = true; break; }
                for (int j = 0; j < i; ++j) if (p[j] > p[i]) weight = -weight;
                if (i && p[i]) factor[n++] = edge[i][p[i]];
            }
            if (zero) continue;
            if (n != 4) throw std::logic_error("Cayley-Menger degree");
            for (int mask = 0; mask < 16; ++mask) {
                U variable = 0, center = 0;
                for (int i = 0; i < 4; ++i)
                    ((mask & (1 << i)) ? variable : center) += factor[i];
                expansion[{variable, center}] += weight;
            }
        } while (std::next_permutation(p.begin(), p.end()));

        // All divisors of every nonzero monomial occur in one of the shifts.
        std::map<U, unsigned> index;
        for (const auto &[keys, w] : expansion) if (w) {
            index.emplace(keys.first, 0);
            index.emplace(keys.second, 0);
        }
        if (index.empty() || index.begin()->first != 0 || index.size() > capacity)
            throw std::logic_error("Cayley-Menger product table");
        for (auto &[key, i] : index) {
            i = unsigned(products.size());
            if (!key) { products.push_back({0,0,0}); continue; }
            unsigned j = std::countr_zero(key) / 3;
            products.push_back({index.at(key - (1u << (3 * j))), j, key});
        }
        for (const auto &[keys, w] : expansion) if (w)
            terms.push_back({index.at(keys.first), index.at(keys.second), w});
    }

    Bounds operator()(const Box &box, int j) const {
        // Write 1024 D_i = c_i + h_i t_i, |t_i| <= 1.
        // The absolute sum before gathering terms is at most 265 * 8192^4.
        I center[capacity], half[capacity], coefficient[capacity];
        center[0] = half[0] = 1;
        std::fill_n(coefficient, products.size(), I(0));
        for (unsigned i = 1; i < products.size(); ++i) {
            const auto &p = products[i];
            const int a = box.lo[p.edge], b = box.hi[p.edge];
            center[i] = center[p.previous] * (b+a);
            half[i] = half[p.previous] * (b-a);
        }
        for (const auto &t : terms)
            coefficient[t.variable] += t.weight * center[t.center];
        Bounds bounds;
        for (unsigned i = 0; i < products.size(); ++i) {
            const I v = coefficient[i] * half[i];
            U key = products[i].powers;
            bounds.value.add(v,key);
            if (j >= 0) {
                // dQ/dt_j has the sign of dP/dD_j. Multiplicity <= 2.
                U m = (key >> (3*j)) & 7u;
                if (m) bounds.derivative.add(v*m, key - (1u << (3*j)));
            }
        }
        return bounds;
    }
};
} // namespace exact
