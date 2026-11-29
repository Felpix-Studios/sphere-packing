#include "t12.hpp"

#include <algorithm>
#include <set>

#include "jx.hpp"
#include "paths.hpp"

namespace d4g {

TypeSystem base_constraints(const TypeCase& z, const Lower& lower, const FloorMap& Q) {
    i64 h = z.h, T = z.T, aH = z.alphaH;
    TypeSystem R;
    unsigned zero_mask = 0;
    for (size_t u = 0; u < z.ext.size(); ++u)
        if (z.ext[u] == 0) zero_mask |= 1u << u;
    std::vector<i64> hdeg_sorted_unique = z.hdeg;
    std::sort(hdeg_sorted_unique.begin(), hdeg_sorted_unique.end());
    hdeg_sorted_unique.erase(std::unique(hdeg_sorted_unique.begin(), hdeg_sorted_unique.end()), hdeg_sorted_unique.end());
    for (i64 pat : z.independent) {
        if (pat & zero_mask) continue;
        i64 k = bit_count(pat);
        for (i64 d : hdeg_sorted_unique) {
            bool skip = false;
            for (size_t u = 0; u < z.ambient.size() && !skip; ++u) {
                i64 du = z.ambient[u];
                if (!(pat >> u & 1) && Q.at({(int)std::max<i64>(0, 20 - du - d), 3}) > T - z.ext[u]) skip = true;
            }
            if (skip) continue;
            i64 dh = d - k;
            if (dh < 2) continue;
            i64 balanced_sum = 0;
            for (i64 i = 0; i < aH; ++i) balanced_sum += comb(floordiv(dh, aH) + (i < mod(dh, aH) ? 1 : 0), 2);
            i64 low = std::max<i64>({1, d - 5, balanced_sum, d - T + Q.at({(int)(21 - d), 4}) - k});
            i64 other;
            if (!lower_get(lower, (int)(h - 1), (int)aH, z.eh - dh, other)) other = 1000000000LL;
            i64 high = std::min<i64>({T - lower.at({21, 5, (int)(61 - d)}), T - Q.at({(int)(21 - d), 4}), comb(dh, 2), T - other});
            if (aH > 1) high = std::min(high, T - Q.at({(int)(h - 1 - dh), (int)(aH - 1)}));
            for (i64 t = low; t <= high; ++t) R.types.push_back({pat, d, t});
        }
    }
    size_t n = R.types.size();
    auto add = [&](std::vector<i64> row, i64 rhs, const std::string& label) {
        R.A.push_back(std::move(row));
        R.b.push_back(rhs);
        R.labels.push_back(label);
    };
    auto eq = [&](const std::vector<i64>& row, i64 rhs, const std::string& label) {
        add(row, rhs, label + "+");
        std::vector<i64> neg;
        for (i64 v : row) neg.push_back(-v);
        add(neg, -rhs, label + "-");
    };
    eq(std::vector<i64>(n, 1), h, "population");
    // Counter(z['hdeg']).items(): first-appearance order
    std::vector<std::pair<i64, i64>> degree_counts;
    for (i64 d : z.hdeg) {
        auto it = std::find_if(degree_counts.begin(), degree_counts.end(), [&](const auto& p) { return p.first == d; });
        if (it == degree_counts.end()) degree_counts.push_back({d, 1});
        else ++it->second;
    }
    for (const auto& [d, count] : degree_counts) {
        std::vector<i64> row;
        for (const auto& ty : R.types) row.push_back(ty[1] == d ? 1 : 0);
        eq(row, count, "degree" + std::to_string(d));
    }
    {
        std::vector<i64> row;
        for (const auto& ty : R.types) row.push_back(ty[2]);
        eq(row, 3 * T, "triangle_incidence");
    }
    for (size_t u = 0; u < z.ext.size(); ++u) {
        std::vector<i64> row, inc;
        for (const auto& ty : R.types) {
            row.push_back((ty[0] >> u) & 1);
            inc.push_back(ty[2] * ((ty[0] >> u) & 1));
        }
        eq(row, z.ext[u], "neighbor" + std::to_string(u));
        add(inc, z.H_incidence_budgets.at(u), "incidence" + std::to_string(u));
    }
    for (i64 I : z.independent) {
        i64 a = bit_count(I);
        if (!a) continue;
        i64 max_non = 0;
        if (a != 5) {
            bool any = false;
            for (i64 m = 0; m <= h; ++m)
                if (Q.at({(int)m, (int)(5 - a)}) <= T) {
                    max_non = any ? std::max(max_non, m) : m;
                    any = true;
                }
            if (!any) throw py::ValueError("max() arg is an empty sequence");
        }
        std::vector<i64> row;
        for (const auto& ty : R.types) row.push_back((ty[0] & I) ? 0 : 1);
        add(row, max_non, "independent" + std::to_string(I));
    }
    return R;
}

TypeSystem t12_constraints(const TypeCase& z, const Lower& lower, const FloorMap& Q) {
    py::require(z.T == 12 && z.h >= 9);
    TypeSystem R = base_constraints(z, lower, Q);
    for (i64 I : z.independent) {
        if (!I) continue;
        std::vector<i64> ks;
        for (i64 v = 0; v < z.u; ++v)
            if (I >> v & 1) ks.push_back(z.ext[v]);
        i64 a = bit_count(I), r = 0, h = z.h;
        for (i64 k : ks) r += k > 0 ? 1 : 0;
        i64 kmax = *std::max_element(ks.begin(), ks.end()), ksum = sum(ks);
        std::vector<i64> ys;
        for (i64 y = kmax; y <= std::min(h, ksum); ++y) {
            i64 w = std::min<i64>(3, r);
            i64 hit = r == 0 ? 0 : floordiv(y + w - 1, w);
            if (hit + Q.at({(int)(h - y), (int)(5 - a)}) <= 12 && (a != 4 || h - y <= 4)) ys.push_back(y);
        }
        py::require(!ys.empty());
        std::vector<i64> low, high;
        for (const auto& ty : R.types) {
            low.push_back((ty[0] & I) ? 0 : 1);
            high.push_back((ty[0] & I) ? 1 : 0);
        }
        R.A.push_back(low);
        R.b.push_back(h - *std::min_element(ys.begin(), ys.end()));
        R.labels.push_back("exactunionlow" + std::to_string(I));
        R.A.push_back(high);
        R.b.push_back(*std::max_element(ys.begin(), ys.end()));
        R.labels.push_back("exactunionhigh" + std::to_string(I));
    }
    return R;
}

bool certify(const std::vector<std::vector<i64>>& matrix, const std::vector<i64>& rhs, size_t width, const js::Value& multipliers) {
    if (!multipliers.is_array() || multipliers.arr.empty()) return false;
    std::set<i64> seen;
    std::vector<std::pair<i64, py::Q>> pairs;
    for (const js::Value& entry : multipliers.arr) {
        if (!entry.is_array() || entry.arr.size() != 2) return false;
        const js::Value& row = entry.arr[0];
        const js::Value& value = entry.arr[1];
        if (!row.is_int()) return false;
        py::Q rq = py::Q::from_integer_string(row.num);
        if (!q_fits_i64(rq)) return false;
        i64 r = q_to_i64(rq);
        if (r < 0 || r >= (i64)rhs.size() || seen.count(r) || !value.is_int()) return false;
        py::Q vq = py::Q::from_integer_string(value.num);
        if (vq.sign() <= 0) return false;
        seen.insert(r);
        pairs.push_back({r, vq});
    }
    py::Q total;
    for (const auto& [r, v] : pairs) total += py::Q((long)rhs[r]) * v;
    if (!(total.sign() < 0)) return false;
    for (size_t c = 0; c < width; ++c) {
        py::Q s;
        for (const auto& [r, v] : pairs) s += py::Q((long)matrix[r].at(c)) * v;
        if (s.sign() < 0) return false;
    }
    return true;
}

std::string fingerprint(const std::vector<std::array<i64, 3>>& types, const std::vector<std::vector<i64>>& matrix, const std::vector<i64>& rhs) {
    std::string t = "[[";
    for (size_t i = 0; i < types.size(); ++i)
        t += std::string(i ? "," : "") + "[" + std::to_string(types[i][0]) + "," + std::to_string(types[i][1]) + "," + std::to_string(types[i][2]) + "]";
    t += "],[";
    for (size_t r = 0; r < matrix.size(); ++r) {
        t += r ? ",[" : "[";
        for (size_t c = 0; c < matrix[r].size(); ++c) t += std::string(c ? "," : "") + std::to_string(matrix[r][c]);
        t += "]";
    }
    t += "],[";
    for (size_t i = 0; i < rhs.size(); ++i) t += std::string(i ? "," : "") + std::to_string(rhs[i]);
    t += "]]";
    return util::sha256_hex(t);
}

void regression() {
    std::vector<std::vector<i64>> matrix = {{1}, {-1}};
    std::vector<i64> rhs = {-1, 0};
    auto mult = [](std::vector<std::pair<js::Value, js::Value>> pairs) {
        js::Value a = jv::arr();
        for (auto& [r, v] : pairs) {
            js::Value e = jv::arr();
            e.push(r);
            e.push(v);
            a.push(e);
        }
        return a;
    };
    py::require(certify(matrix, rhs, 1, mult({{jv::i(0), jv::i(1)}})));
    std::vector<js::Value> mutants = {
        mult({{jv::i(0), jv::i(-1)}}),
        mult({{jv::i(2), jv::i(1)}}),
        mult({{jv::b(true), jv::i(1)}}),               // True is a bool, not an int
        mult({{jv::i(0), js::Value::real(1.5)}}),
        mult({{jv::i(0), jv::i(2)}, {jv::i(0), jv::i(1)}}),
        mult({{jv::i(1), jv::i(1)}}),
        jv::arr()};
    for (const js::Value& m : mutants) py::require(!certify(matrix, rhs, 1, m));
    py::require(!certify({{-1}}, {-1}, 1, mult({{jv::i(0), jv::i(1)}})));
}

TypeCase enrich(const js::Value& profile, const js::Value& part, const Catalog& cat) {
    TypeCase c;
    i64 order = part.at("order").as_i64();
    for (const js::Value& x : part.at("ambient").arr) c.ambient.push_back(x.as_i64());
    std::vector<i64> external;
    for (const js::Value& x : part.at("external_degrees").arr) external.push_back(x.as_i64());
    const auto& adjacency = cat.levels.at(order).graphs.at(part.at("catalog_index").as_i64());
    std::vector<i64> inside;
    for (unsigned m : adjacency) inside.push_back(bit_count(m));
    py::require((i64)c.ambient.size() == order && (i64)external.size() == order && (i64)inside.size() == order);
    for (i64 i = 0; i < order; ++i) py::require(c.ambient[i] == inside[i] + external[i]);
    std::vector<i64> bearing;
    for (const js::Value& x : profile.at("degrees").arr) bearing.push_back(x.as_i64());
    for (i64 d : c.ambient) {
        auto it = std::find(bearing.begin(), bearing.end(), d);
        if (it == bearing.end()) throw py::ValueError("list.remove(x): x not in list");
        bearing.erase(it);
    }
    std::vector<unsigned> independent;
    for (unsigned mask = 0; mask < (1u << order); ++mask) {
        bool ok = true;
        for (i64 v = 0; v < order && ok; ++v)
            if (mask >> v & 1) ok = !(adjacency[v] & mask);
        if (ok) independent.push_back(mask);
    }
    unsigned free_nonattachment = 0;
    for (i64 v = 0; v < order; ++v)
        if (external[v] == 0) free_nonattachment |= 1u << v;
    i64 best = INT64_MIN;
    for (unsigned m : independent)
        if ((m & free_nonattachment) == m) best = std::max<i64>(best, bit_count(m));
    i64 alpha = 5 - best;
    for (i64 l = 0; l < order; ++l)
        for (i64 r = l + 1; r < order; ++r)
            if (adjacency[l] >> r & 1) c.u_edges.push_back({l, r});
    py::require((i64)bearing.size() == 22 - order && 1 <= alpha && alpha <= 5);
    c.u = order;
    c.h = 22 - order;
    c.ext = external;
    c.hdeg = bearing;
    for (unsigned m : independent) c.independent.push_back(m);
    c.alphaH = alpha;
    c.T = 12;
    c.eh = 61 - (i64)c.u_edges.size() - sum(external);
    for (i64 d : c.ambient) c.H_incidence_budgets.push_back(d == 4 ? 1 : 3);
    return c;
}

bool is_five_cycle(const TypeCase& c) {
    if (c.u != 5 || c.ambient != std::vector<i64>(5, 5)) return false;
    for (i64 v = 0; v < 5; ++v) {
        i64 deg = 0;
        for (const auto& e : c.u_edges) deg += (e.first == v || e.second == v) ? 1 : 0;
        if (deg != 2) return false;
    }
    return true;
}

}  // namespace d4g
