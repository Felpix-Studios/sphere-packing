#include "tables.hpp"

#include <algorithm>

#include "rational.hpp"
#include "util.hpp"

namespace d4g {

i64 balanced(i64 count, i64 parts, i64 order) {
    i64 total = 0;
    for (i64 offset = 0; offset < parts; ++offset) total = add(total, comb(floordiv(add(count, offset), parts), order));
    return total;
}

i64 mincost(const std::vector<std::pair<i64, i64>>& options, i64 width, i64 total) {
    std::vector<std::pair<i64, i64>> hull;
    for (const auto& [degree, cost] : options) {
        while (hull.size() >= 2) {
            auto first = hull[hull.size() - 2], second = hull[hull.size() - 1];
            // (second[1]-first[1])*(degree-second[0]) < (cost-second[1])*(second[0]-first[0])
            if (mul(sub(second.second, first.second), sub(degree, second.first)) <
                mul(sub(cost, second.second), sub(second.first, first.first)))
                break;
            hull.pop_back();
        }
        hull.push_back({degree, cost});
    }
    for (size_t index = 0; index < hull.size(); ++index) {
        i64 point = hull[index].first, value = hull[index].second;
        if (mul(width, point) == total) return mul(width, value);
        if (mul(width, point) > total) {
            if (!index) break;
            i64 low = hull[index - 1].first, base = hull[index - 1].second;
            // width*base - (-(total-width*low)*(value-base)//(point-low))
            i64 numerator = mul(-sub(total, mul(width, low)), sub(value, base));
            return sub(mul(width, base), floordiv(numerator, sub(point, low)));
        }
    }
    return 1000000000LL;  // 10**9
}

i64 minsum_two_support(std::vector<std::pair<i64, i64>> rows, i64 n, i64 total) {
    i64 out = INF;
    std::sort(rows.begin(), rows.end());
    for (const auto& [d, c] : rows)
        if (mul(n, d) == total) out = std::min(out, mul(n, c));
    for (size_t i = 0; i < rows.size(); ++i) {
        i64 d1 = rows[i].first, c1 = rows[i].second;
        if (mul(n, d1) >= total) break;
        for (size_t j = i + 1; j < rows.size(); ++j) {
            i64 d2 = rows[j].first, c2 = rows[j].second;
            if (mul(n, d2) <= total) continue;
            i64 num = add(mul(sub(mul(n, d2), total), c1), mul(sub(total, mul(n, d1)), c2));
            i64 den = sub(d2, d1);
            out = std::min(out, -floordiv(-num, den));
        }
    }
    return out;
}

std::vector<i64> hereditary() {
    using py::Q;
    Q top = Q::parse("20161/10000");
    Q cosine = Q(1) - Q(2) / (top * top);
    Q cut = Q::parse("737/1000");
    if (cosine != Q::parse("206465921/406465921")) throw py::ValueError("wrong angular cap");
    for (int count = 1; count < SIZE; ++count) {
        Q lhs = Q(count) + Q(count) * Q(count - 1) * cosine;
        Q rhs = (Q(1) + Q(count - 1) * cut).pow(2);
        if (!(lhs <= rhs)) throw py::ValueError("negative projection envelope");
    }
    std::vector<i64> out;
    for (int count = 0; count <= SIZE; ++count) {
        Q value = Q(count * (count - 8), 8) / (cosine * (cut + cosine));
        fmpz_t c;
        fmpz_init(c);
        fmpz_cdiv_q(c, fmpq_numref(value.v), fmpq_denref(value.v));
        i64 ceilv = fmpz_get_si(c);
        if (!fmpz_fits_si(c)) throw py::OverflowError("hereditary floor");
        fmpz_clear(c);
        out.push_back(std::max<i64>(0, ceilv));
    }
    return out;
}

static std::vector<i64> make_caps() {
    std::vector<i64> caps = {0};
    for (int alpha = 1; alpha <= 5; ++alpha) {
        i64 size = 1 + alpha + caps.back();
        caps.push_back(size - mod(mul(alpha, size), 2));
    }
    return caps;
}

HullTable::HullTable(const std::vector<Seed>& seeds) {
    std::vector<i64> caps = make_caps();
    for (int size = 0; size < SIZE; ++size) {
        for (int alpha = 1; alpha <= 5; ++alpha) {
            i64 first = balanced(size, alpha, 2), last = comb(size, 2);
            std::vector<i64> least(comb(size, 3) + 1, last + 1);
            for (i64 edges = first; edges <= last; ++edges) {
                i64 left = std::max<i64>(0, size - caps[alpha]), right = comb(size, 3);
                if (edges == first) {
                    left = balanced(size, alpha, 3);
                } else if (edges == last) {
                    left = right;
                } else {
                    while (left < right) {
                        i64 mid = floordiv(left + right, 2);
                        Options opts = options(size, alpha, edges, mid);
                        std::vector<std::pair<i64, i64>> a, b;
                        for (const auto& [key, v] : opts) {
                            a.push_back({key, v.removed});
                            b.push_back({key, add(v.minimum, mul(key, key))});
                        }
                        if (mincost(a, size, 2 * edges) <= mul(size - 3, mid) &&
                            mincost(b, size, 2 * edges) <= add(mul(size, edges), mul(3, mid)))
                            right = mid;
                        else
                            left = mid + 1;
                    }
                }
                for (const Seed& s : seeds)
                    if (size == s.size && alpha == s.alpha) left = std::max(left, s.value);
                lower[{size, alpha, (int)edges}] = left;
                least.at(left) = std::min(least.at(left), edges);
            }
            for (size_t j = 1; j < least.size(); ++j) least[j] = std::min(least[j], least[j - 1]);
            edge[{size, alpha}] = least;
        }
    }
}

Options HullTable::options(int size, int alpha, i64 edges, i64 triangles) const {
    Options out;
    for (i64 degree = 0; degree < size; ++degree) {
        i64 removed;
        i64 through = balanced(degree, alpha, 2);
        if (!lower_get(lower, size - 1, alpha, edges - degree, removed) || removed + through > triangles) continue;
        i64 count = size - 1 - degree;
        const std::vector<i64>& row = edge.at({(int)count, alpha - 1});   // KeyError for alpha == 1, as in Python
        i64 minimum = row.at(std::min<i64>(triangles - through, (i64)row.size() - 1));
        if (minimum <= comb(count, 2)) out.push_back({degree, Option{removed, minimum, through}});
    }
    return out;
}

Induction::Induction(int nmax, int amax, const std::map<std::pair<int, int>, i64>& seeds) {
    caps = {0};
    for (int a = 1; a <= amax; ++a) {
        i64 raw = 1 + a + caps.back();
        caps.push_back(raw - mod(mul(a, raw), 2));
    }
    for (const auto& [key, t] : seeds)
        py::require(t >= 0 && t <= comb(key.first, 3), "seed out of range");
    for (int n = 0; n <= nmax; ++n) {
        for (int a = 1; a <= amax; ++a) {
            i64 seed = 0;
            auto it = seeds.find({n, a});
            if (it != seeds.end()) seed = it->second;
            i64 smallest = balanced(n, a, 2), largest = comb(n, 2);
            std::vector<i64> lookup(comb(n, 3) + 1, INF);
            for (i64 e = smallest; e <= largest; ++e) {
                i64 low;
                if (e == smallest) {
                    low = std::max(seed, balanced(n, a, 3));
                } else if (e == largest) {
                    low = std::max(seed, comb(n, 3));
                } else {
                    low = std::max<i64>({0, n - caps[a], seed});
                    i64 high = comb(n, 3);
                    while (low < high) {
                        i64 t = floordiv(low + high, 2);
                        Options o = options(n, a, e, t);
                        std::vector<std::pair<i64, i64>> r, s;
                        for (const auto& [d, v] : o) {
                            r.push_back({d, v.removed});
                            s.push_back({d, add(v.minimum, mul(d, d))});
                        }
                        i64 removed = minsum_two_support(r, n, 2 * e);
                        i64 nonadjacent = minsum_two_support(s, n, 2 * e);
                        if (removed <= mul(n - 3, t) && nonadjacent <= add(mul(n, e), mul(3, t)))
                            high = t;
                        else
                            low = t + 1;
                    }
                }
                lower[{n, a, (int)e}] = low;
                lookup.at(low) = std::min(lookup.at(low), e);
            }
            for (size_t i = 1; i < lookup.size(); ++i) lookup[i] = std::min(lookup[i], lookup[i - 1]);
            min_edge[{n, a}] = lookup;
        }
    }
}

Options Induction::options(int n, int a, i64 e, i64 t) const {
    Options out;
    for (i64 d = 0; d < n; ++d) {
        i64 remove;
        i64 through = balanced(d, a, 2);
        if (!lower_get(lower, n - 1, a, e - d, remove) || remove + through > t) continue;
        i64 k = n - 1 - d, nonadjacent;
        if (a == 1) {
            if (k) continue;
            nonadjacent = 0;
        } else {
            const std::vector<i64>& row = min_edge.at({(int)k, a - 1});
            nonadjacent = row.at(std::min<i64>(t - through, (i64)row.size() - 1));
        }
        if (nonadjacent <= comb(k, 2)) out.push_back({d, Option{remove, nonadjacent, through}});
    }
    return out;
}

std::vector<Seed> seeds_of(const std::string& name) {
    if (name == "unseeded") return {};
    if (name == "base") return {{10, 3, 4}};
    if (name == "v2") return {{10, 3, 4}, {14, 4, 3}};
    if (name == "v3") return {{10, 3, 4}, {14, 4, 3}, {15, 4, 5}, {16, 4, 6}};
    if (name == "v4") return {{10, 3, 4}, {14, 4, 4}, {15, 4, 5}, {16, 4, 6}};
    if (name == "v5") return {{10, 3, 4}, {14, 4, 4}, {15, 4, 6}, {16, 4, 6}};
    if (name == "v6") return {{10, 3, 4}, {14, 4, 4}, {15, 4, 7}, {16, 4, 6}};
    if (name == "v7") return {{9, 2, 13}, {13, 3, 13}, {10, 3, 4}, {14, 4, 4}, {15, 4, 7}, {16, 4, 6}};
    if (name == "v8") return {{9, 2, 13}, {13, 3, 14}, {10, 3, 4}, {14, 4, 4}, {15, 4, 7}, {16, 4, 6}};
    if (name == "v9") return {{9, 2, 13}, {13, 3, 15}, {10, 3, 4}, {14, 4, 4}, {15, 4, 7}, {16, 4, 6}};
    if (name == "v10") return {{9, 2, 13}, {13, 3, 16}, {12, 3, 10}, {10, 3, 4}, {14, 4, 4}, {15, 4, 7}, {16, 4, 6}};
    if (name == "q13_sixteen") return {{9, 2, 13}, {13, 3, 16}, {10, 3, 4}, {14, 4, 4}, {15, 4, 7}, {16, 4, 6}};
    throw py::ValueError("unknown table " + name);
}

HullTable make_table(const std::string& name) { return HullTable(seeds_of(name)); }

std::string digest(const Lower& lower) {
    // sha256(json.dumps([[*k,v] for k,v in sorted(table.lower.items())], separators=(',',':')))
    std::string text = "[";
    bool first = true;
    for (const auto& [k, v] : lower) {  // std::map order is the sorted order of the key tuples
        if (!first) text += ",";
        first = false;
        text += "[" + std::to_string(k[0]) + "," + std::to_string(k[1]) + "," + std::to_string(k[2]) + "," + std::to_string(v) + "]";
    }
    text += "]";
    return util::sha256_hex(text);
}

std::map<std::pair<int, int>, i64> floors_by_order(const Lower& lower) {
    std::map<std::pair<int, int>, i64> floors;
    for (const auto& [k, value] : lower) {
        auto key = std::make_pair(k[0], k[1]);
        auto it = floors.find(key);
        if (it == floors.end()) floors[key] = value;
        else it->second = std::min(it->second, value);
    }
    return floors;
}

i64 q_floor(const Lower& lower, int n, int a) {
    bool found = false;
    i64 best = 0;
    for (const auto& [k, v] : lower)
        if (k[0] == n && k[1] == a && (!found || v < best)) {
            best = v;
            found = true;
        }
    if (!found) throw py::ValueError("min() arg is an empty sequence");
    return best;
}

bool lower_get(const Lower& lower, int n, int a, i64 e, i64& out) {
    if (e < INT32_MIN || e > INT32_MAX) return false;
    auto it = lower.find({n, a, (int)e});
    if (it == lower.end()) return false;
    out = it->second;
    return true;
}

}  // namespace d4g
