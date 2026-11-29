// Python int helpers on checked 64-bit integers: floor division and modulo, math.comb,
// bit_count, sorting helpers. Every operation that can overflow throws OverflowError.
// Values that can exceed 64 bits (the census scale, certificate denominators) use py::Q.
#pragma once
#include <algorithm>
#include <cstdint>
#include <string>
#include <vector>

#include "pyerr.hpp"

namespace d4g {

using i64 = long long;

inline i64 add(i64 a, i64 b) {
    i64 r;
    if (__builtin_add_overflow(a, b, &r)) throw py::OverflowError("integer overflow in add");
    return r;
}
inline i64 sub(i64 a, i64 b) {
    i64 r;
    if (__builtin_sub_overflow(a, b, &r)) throw py::OverflowError("integer overflow in sub");
    return r;
}
inline i64 mul(i64 a, i64 b) {
    i64 r;
    if (__builtin_mul_overflow(a, b, &r)) throw py::OverflowError("integer overflow in mul");
    return r;
}
// a // b with Python semantics (floor), ZeroDivisionError on b == 0.
inline i64 floordiv(i64 a, i64 b) {
    if (b == 0) throw py::ZeroDivisionError("integer division or modulo by zero");
    if (a == INT64_MIN && b == -1) throw py::OverflowError("integer overflow in floordiv");
    i64 q = a / b, r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) --q;
    return q;
}
// a % b with Python semantics (sign of b).
inline i64 mod(i64 a, i64 b) {
    if (b == 0) throw py::ZeroDivisionError("integer division or modulo by zero");
    if (b == -1) return 0;
    i64 r = a % b;
    if (r != 0 && ((r < 0) != (b < 0))) r += b;
    return r;
}
// -(-a // b): ceiling division.
inline i64 ceildiv(i64 a, i64 b) { return -floordiv(-a, b); }

// math.comb(n, k) for n, k >= 0; 0 when k > n. Throws OverflowError beyond 64 bits.
inline i64 comb(i64 n, i64 k) {
    if (n < 0 || k < 0) throw py::ValueError("comb arguments must be non-negative");
    if (k > n) return 0;
    k = std::min(k, n - k);
    unsigned __int128 r = 1;
    for (i64 i = 1; i <= k; ++i) {
        r = r * (unsigned __int128)(n - k + i) / (unsigned __int128)i;  // exact at each step
        if (r > (unsigned __int128)INT64_MAX) throw py::OverflowError("comb result too large");
    }
    return (i64)r;
}

inline int bit_count(unsigned long long x) { return __builtin_popcountll(x); }

// sum of a vector with overflow checks
inline i64 sum(const std::vector<i64>& v) {
    i64 s = 0;
    for (i64 x : v) s = add(s, x);
    return s;
}

// list.count
inline i64 count_of(const std::vector<i64>& v, i64 x) { return std::count(v.begin(), v.end(), x); }

inline std::vector<i64> sorted_desc(std::vector<i64> v) {
    std::sort(v.begin(), v.end(), std::greater<i64>());
    return v;
}

}  // namespace d4g

namespace d4g {

// Iteration order of CPython's set(iterable_of_ints) for non-negative ints (hash(i) == i), by
// emulating Objects/setobject.c: slot = hash & mask, LINEAR_PROBES = 9, perturbation 5, resize
// to the next power of two above 4 * used when fill * 5 >= mask * 3 (used <= 50000).
inline std::vector<i64> pyset_order(const std::vector<i64>& values) {
    constexpr size_t LINEAR_PROBES = 9, PERTURB_SHIFT = 5;
    struct Slot {
        bool used = false;
        i64 key = 0;
    };
    std::vector<Slot> table(8);
    size_t mask = 7, fill = 0;
    auto insert_clean = [](std::vector<Slot>& t, size_t m, i64 key) {
        size_t perturb = (size_t)key, i = (size_t)key & m;
        while (true) {
            if (!t[i].used) { t[i] = {true, key}; return; }
            if (i + LINEAR_PROBES <= m) {
                for (size_t j = 1; j <= LINEAR_PROBES; ++j)
                    if (!t[i + j].used) { t[i + j] = {true, key}; return; }
            }
            perturb >>= PERTURB_SHIFT;
            i = (i * 5 + 1 + perturb) & m;
        }
    };
    for (i64 key : values) {
        if (key < 0) throw py::ValueError("set order is emulated for non-negative ints only");
        size_t perturb = (size_t)key, i = (size_t)key & mask;
        bool present = false;
        bool placed = false;
        while (!placed && !present) {
            size_t probes = (i + LINEAR_PROBES <= mask) ? LINEAR_PROBES : 0;
            for (size_t j = 0; j <= probes; ++j) {
                Slot& e = table[i + j];
                if (!e.used) { e = {true, key}; placed = true; break; }
                if (e.key == key) { present = true; break; }
            }
            if (placed || present) break;
            perturb >>= PERTURB_SHIFT;
            i = (i * 5 + 1 + perturb) & mask;
        }
        if (present) continue;
        ++fill;
        if (fill * 5 >= mask * 3) {
            size_t minused = fill * 4, newsize = 8;
            while (newsize <= minused) newsize <<= 1;
            std::vector<Slot> bigger(newsize);
            for (const Slot& e : table)
                if (e.used) insert_clean(bigger, newsize - 1, e.key);
            table = std::move(bigger);
            mask = newsize - 1;
        }
    }
    std::vector<i64> out;
    for (const Slot& e : table)
        if (e.used) out.push_back(e.key);
    return out;
}

// A Counter/dict of str keys that keeps insertion order (as Python dicts do).
struct OrderedCounter {
    std::vector<std::pair<std::string, i64>> items;
    i64& operator[](const std::string& key) {
        for (auto& kv : items)
            if (kv.first == key) return kv.second;
        items.push_back({key, 0});
        return items.back().second;
    }
    i64 get(const std::string& key) const {
        for (const auto& kv : items)
            if (kv.first == key) return kv.second;
        return 0;
    }
    bool has(const std::string& key) const {
        for (const auto& kv : items)
            if (kv.first == key) return true;
        return false;
    }
};

}  // namespace d4g
