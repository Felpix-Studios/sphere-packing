#include "typesys.hpp"

#include <algorithm>
#include <functional>
#include <set>

#include "jx.hpp"

namespace d4g {

namespace {

// ---- bit masks over type indices (Python ints of arbitrary size) ----
using Mask = std::vector<unsigned long long>;

Mask make_mask(size_t bits) { return Mask((bits + 63) / 64 + 1, 0ULL); }
void mask_set(Mask& m, size_t j) { m[j / 64] |= 1ULL << (j % 64); }
bool mask_test(const Mask& m, size_t j) { return (m[j / 64] >> (j % 64)) & 1ULL; }
bool mask_subset(const Mask& a, const Mask& b) {   // a & b == a
    for (size_t i = 0; i < a.size(); ++i)
        if ((a[i] & b[i]) != a[i]) return false;
    return true;
}
struct MaskLess {   // numeric order of equal-length masks: most significant word first
    bool operator()(const Mask& a, const Mask& b) const {
        for (size_t i = a.size(); i-- > 0;)
            if (a[i] != b[i]) return a[i] < b[i];
        return false;
    }
};
std::string mask_label(const Mask& m) {   // str(int(mask)): the decimal text of the bit mask, as the f-string of the Python labels
    py::Q v;
    const py::Q base(4294967296L);
    for (size_t i = m.size(); i-- > 0;) {
        v = v * base + py::Q((long)(m[i] >> 32));
        v = v * base + py::Q((long)(m[i] & 0xFFFFFFFFULL));
    }
    return v.str();
}

std::vector<i64> neighbor_masks(const FreeCase& z) {   // adj[a] of both versions
    std::vector<i64> adj(z.u, 0);
    for (const auto& [v, w] : z.u_edges) {
        adj[v] |= 1LL << w;
        adj[w] |= 1LL << v;
    }
    return adj;
}

// Counter(z['hdeg'])
i64 degree_count(const std::vector<i64>& hdeg, i64 d) { return count_of(hdeg, d); }

void put(SparseRow& row, i64 key, i64 value) {   // d[key] = value
    for (auto& kv : row)
        if (kv.first == key) {
            kv.second = value;
            return;
        }
    row.push_back({key, value});
}
SparseRow nonzero(const SparseRow& row) {
    SparseRow out;
    for (const auto& kv : row)
        if (kv.second) out.push_back(kv);
    return out;
}
SparseRow negated(const SparseRow& row) {
    SparseRow out;
    for (const auto& kv : row)
        if (kv.second) out.push_back({kv.first, -kv.second});
    return out;
}

bool compatible_producer(const Type3& a, const Type3& b, const FloorMap& Q, i64 T) {
    i64 p = a.pat, d = a.d, t = a.t, q = b.pat, e = b.d, s = b.t;
    if (p & q) return false;
    if (s > T - Q.at({(int)(21 - d), 4}) || t > T - Q.at({(int)(21 - e), 4})) return false;
    if (t == 1 && s > T - Q.at({(int)(21 - d), 4}) - (d - bit_count(p)) + 2) return false;
    if (s == 1 && t > T - Q.at({(int)(21 - e), 4}) - (e - bit_count(q)) + 2) return false;
    if (d == 4 && t == 2 && p == 0 && s > 1) return false;
    if (e == 4 && s == 2 && q == 0 && t > 1) return false;
    return true;
}

bool compatible_independent(const Type3& left, const Type3& right, const FloorMap& Q, i64 T) {
    i64 p = left.pat, d = left.d, t = left.t, q = right.pat, e = right.d, s = right.t;
    if (p & q) return false;
    i64 Cleft = T - Q.at({(int)(21 - d), 4}), Cright = T - Q.at({(int)(21 - e), 4});
    if (s > Cleft || t > Cright) return false;
    if (t == 1 && s + (d - bit_count(p)) - 2 > Cleft) return false;
    if (s == 1 && t + (e - bit_count(q)) - 2 > Cright) return false;
    if (d == 4 && t == 2 && p == 0 && s != 1) return false;
    if (e == 4 && s == 2 && q == 0 && t != 1) return false;
    return true;
}

}  // namespace

bool type_compatible(const Type3& a, const Type3& b, const FloorMap& Q, i64 T, bool independent) {
    return independent ? compatible_independent(a, b, Q, T) : compatible_producer(a, b, Q, T);
}

namespace {

std::vector<Type3> to_types(const std::vector<std::array<i64, 3>>& v) {
    std::vector<Type3> out;
    for (const auto& a : v) out.push_back({a[0], a[1], a[2]});
    return out;
}
std::vector<std::array<i64, 3>> from_types(const std::vector<Type3>& v) {
    std::vector<std::array<i64, 3>> out;
    for (const auto& t : v) out.push_back({t.pat, t.d, t.t});
    return out;
}

using Compat = bool (*)(const Type3&, const Type3&, const FloorMap&, i64);

// The stronger system, in the producer's form (restrict = true selects the producer text) and in the independent form.
ScalarSystem stronger(const FreeCase& z, const TypeSystem& original, const FloorMap& Q, Compat compatible, bool producer, bool clique = false,
                      bool attachment = false) {
    ScalarSystem S;
    i64 T = z.T, u = z.u;
    py::require(T == 13);
    std::vector<i64> adj = neighbor_masks(z);
    std::vector<i64> dom;
    for (i64 a = 0; a < (i64)z.ambient.size(); ++a)
        if (z.ambient[a] == 5) dom.push_back(a);
    std::vector<Type3> types = to_types(original.types);
    std::vector<i64> allowed, removed;
    i64 sevens = count_of(z.hdeg, 7);
    for (i64 i = 0; i < (i64)types.size(); ++i) {
        bool ok = true;
        // t13_W287_clique_constraints: a degree-7 type needs at least C(sevens - 1, 2) triangles (the same as (s-1)(s-2)//2)
        if (clique && types[i].d == 7 && !(types[i].t >= floordiv(mul(sevens - 1, sevens - 2), 2))) ok = false;
        for (i64 a = 0; a < u; ++a) {
            const Type3& ty = types[i];
            bool cond = producer ? (ty.t <= z.H_incidence_budgets[a] - z.ext[a] + 1) : (ty.t + z.ext[a] - 1 <= z.H_incidence_budgets[a]);
            if ((ty.pat >> a & 1) && !cond) ok = false;
        }
        (ok ? allowed : removed).push_back(i);
    }
    while (true) {
        std::vector<i64> bad;
        for (i64 i : allowed) {
            const Type3& ti = types[i];
            bool impossible = false;
            for (i64 a : dom) {
                if ((ti.pat >> a & 1) || (ti.pat & adj[a])) continue;
                bool any = false;
                for (i64 j : allowed)
                    if ((types[j].pat >> a & 1) && compatible(ti, types[j], Q, T)) { any = true; break; }
                if (!any) { impossible = true; break; }
            }
            if (impossible) bad.push_back(i);
        }
        if (bad.empty()) break;
        removed.insert(removed.end(), bad.begin(), bad.end());
        std::set<i64> rejected(bad.begin(), bad.end());
        std::vector<i64> next;
        for (i64 i : allowed)
            if (!rejected.count(i)) next.push_back(i);
        allowed = next;
    }
    std::vector<Type3> kept;
    for (i64 i : allowed) kept.push_back(types[i]);
    S.types = kept;
    for (const auto& row : original.A) {
        std::vector<i64> r;
        for (i64 i : allowed) r.push_back(row[i]);
        S.A.push_back(r);
    }
    S.b = original.b;
    S.labels = original.labels;
    S.removed = removed;
    size_t n = S.types.size();
    for (i64 a : dom) {
        std::vector<std::pair<size_t, Mask>> support;   // i -> mask
        for (size_t i = 0; i < n; ++i) {
            const Type3& v = S.types[i];
            if ((v.pat >> a & 1) || (v.pat & adj[a])) continue;
            Mask m = make_mask(n);
            for (size_t j = 0; j < n; ++j)
                if ((S.types[j].pat >> a & 1) && compatible(v, S.types[j], Q, T)) mask_set(m, j);
            support.push_back({i, m});
        }
        std::set<Mask, MaskLess> masks;
        for (const auto& [i, m] : support) masks.insert(m);
        for (const Mask& mask : masks) {
            std::vector<i64> row(n, 0);
            for (const auto& [i, m] : support)
                if (mask_subset(m, mask)) row[i] += 1;
            for (size_t j = 0; j < n; ++j)
                if (mask_test(mask, j)) row[j] -= S.types[j].d - bit_count(S.types[j].pat);
            S.A.push_back(row);
            S.b.push_back(0);
            S.labels.push_back("domination_supply_" + std::to_string(a) + "_" + mask_label(mask));
        }
    }
    if (attachment && sevens == 4) {
        // t13_W287_attachment_constraints: the four-anchor distinct attachment capacity row
        i64 fives = count_of(z.ambient, 5);
        py::require(z.T == 13 && fives + count_of(z.hdeg, 5) + count_of(z.hdeg, 6) == 15);
        i64 mask = 0;
        for (i64 a = 0; a < (i64)z.ambient.size(); ++a)
            if (z.ambient[a] == 5) mask |= 1LL << a;
        std::vector<Type3> anchors;
        for (const Type3& t : S.types)
            if (t.d == 7) anchors.push_back(t);
        std::vector<i64> row;
        for (const Type3& t : S.types) {
            if (t.d == 7) {
                row.push_back(-bit_count(t.pat & mask));
            } else if (t.d == 5 || t.d == 6) {
                bool any = false;
                for (const Type3& a : anchors)
                    if (compatible(t, a, Q, 13)) any = true;
                row.push_back(any ? 0 : 1);
            } else {
                row.push_back(0);
            }
        }
        S.A.push_back(row);
        S.b.push_back(1 - fives);
        S.labels.push_back("four_anchor_distinct_attachment_capacity");
    }
    return S;
}

FlowSystem flow_from(const FreeCase& z, const ScalarSystem& S, const FloorMap& Q, Compat compatible) {
    FlowSystem F;
    F.types = S.types;
    size_t nt = F.types.size();
    i64 T = z.T;
    for (i64 i = 0; i < (i64)nt; ++i)
        for (i64 j = i; j < (i64)nt; ++j)
            if (compatible(F.types[i], F.types[j], Q, T)) F.pairs.push_back({i, j});
    for (size_t r = 0; r < S.A.size(); ++r) {
        SparseRow row;
        for (size_t j = 0; j < S.A[r].size(); ++j)
            if (S.A[r][j]) row.push_back({(i64)j, S.A[r][j]});
        F.rows.push_back(row);
        F.rhs.push_back(S.b[r]);
        F.names.push_back(S.labels[r]);
    }
    auto add = [&](const SparseRow& row, i64 c, const std::string& l) {
        F.rows.push_back(nonzero(row));
        F.rhs.push_back(c);
        F.names.push_back(l);
    };
    auto eq = [&](const SparseRow& row, i64 c, const std::string& l) {
        add(row, c, l + "+");
        F.rows.push_back(negated(row));
        F.rhs.push_back(-c);
        F.names.push_back(l + "-");
    };
    struct Inc {
        i64 k, j, mult;
    };
    std::vector<std::vector<Inc>> incident(nt);
    for (size_t idx = 0; idx < F.pairs.size(); ++idx) {
        i64 k = (i64)(nt + idx), i = F.pairs[idx].first, j = F.pairs[idx].second;
        incident[i].push_back({k, j, i == j ? 2 : 1});
        if (i != j) incident[j].push_back({k, i, 1});
    }
    std::vector<i64> adj = neighbor_masks(z);
    for (i64 i = 0; i < (i64)nt; ++i) {
        const Type3& ty = F.types[i];
        i64 p = ty.pat, d = ty.d, t = ty.t;
        SparseRow row;
        for (const Inc& c : incident[i]) put(row, c.k, c.mult);
        put(row, i, -(d - bit_count(p)));
        eq(row, 0, "degreeflow" + std::to_string(i));
        i64 C = T - Q.at({(int)(21 - d), 4});
        i64 cap = t <= 2 ? 2 * C : 3 * C - t;
        row.clear();
        for (const Inc& c : incident[i]) put(row, c.k, c.mult * F.types[c.j].t);
        put(row, i, -cap);
        add(row, 0, "neighborincupper" + std::to_string(i));
        row.clear();
        for (const Inc& c : incident[i]) put(row, c.k, -c.mult * F.types[c.j].t);
        put(row, i, 2 * t);
        add(row, 0, "neighborinclower" + std::to_string(i));
        for (i64 a = 0; a < (i64)z.ambient.size(); ++a)
            if (z.ambient[a] == 5 && !(p >> a & 1) && !(p & adj[a])) {
                row.clear();
                for (const Inc& c : incident[i])
                    if (F.types[c.j].pat >> a & 1) put(row, c.k, -c.mult);
                put(row, i, 1);
                add(row, 0, "dominationflow" + std::to_string(i) + "_" + std::to_string(a));
            }
    }
    for (size_t idx = 0; idx < F.pairs.size(); ++idx) {
        i64 k = (i64)(nt + idx), i = F.pairs[idx].first, j = F.pairs[idx].second;
        if (i == j) {
            SparseRow row;
            put(row, k, 2);
            put(row, i, -(degree_count(z.hdeg, F.types[i].d) - 1));
            add(row, 0, "edgecapacity" + std::to_string(k));
        } else {
            SparseRow a_row, b_row;
            put(a_row, k, 1);
            put(a_row, i, -degree_count(z.hdeg, F.types[j].d));
            add(a_row, 0, "edgecapacity" + std::to_string(k) + "_a");
            put(b_row, k, 1);
            put(b_row, j, -degree_count(z.hdeg, F.types[i].d));
            add(b_row, 0, "edgecapacity" + std::to_string(k) + "_b");
        }
    }
    return F;
}

}  // namespace

TypeCase type_case_of(const FreeCase& c) {
    TypeCase t;
    t.u = c.u;
    t.h = c.h;
    t.alphaH = c.alphaH;
    t.T = c.T;
    t.eh = c.eh;
    t.ambient = c.ambient;
    t.ext = c.ext;
    t.hdeg = c.hdeg;
    t.independent = c.independent;
    t.H_incidence_budgets = c.H_incidence_budgets;
    t.u_edges = c.u_edges;
    return t;
}

TypeSystem type_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    TypeSystem R = base_constraints(type_case_of(z), lower, Q);
    for (const auto& [I, ys] : z.allowed_unions) {
        std::vector<i64> low, high;
        for (const auto& ty : R.types) {
            low.push_back((ty[0] & I) ? 0 : 1);
            high.push_back((ty[0] & I) ? 1 : 0);
        }
        R.A.push_back(low);
        R.b.push_back(z.h - *std::min_element(ys.begin(), ys.end()));
        R.labels.push_back("exactunionlow" + std::to_string(I));
        R.A.push_back(high);
        R.b.push_back(*std::max_element(ys.begin(), ys.end()));
        R.labels.push_back("exactunionhigh" + std::to_string(I));
    }
    return R;
}

TypeSystem type_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    i64 u = z.u, h = z.h, T = z.T, aH = z.alphaH;
    py::require(u + h == 22);
    TypeSystem R;
    i64 zero = 0;
    for (i64 v = 0; v < (i64)z.ext.size(); ++v)
        if (z.ext[v] == 0) zero |= 1LL << v;
    std::vector<i64> degrees = z.hdeg;
    std::sort(degrees.begin(), degrees.end());
    degrees.erase(std::unique(degrees.begin(), degrees.end()), degrees.end());
    for (i64 mask : z.independent) {
        if (mask & zero) continue;
        i64 chosen_count = bit_count(mask);
        for (i64 d : degrees) {
            bool skip = false;
            for (i64 v = 0; v < u && !skip; ++v)
                if (!(mask >> v & 1) && Q.at({(int)std::max<i64>(0, 20 - z.ambient[v] - d), 3}) + z.ext[v] > T) skip = true;
            if (skip) continue;
            i64 dh = d - chosen_count;
            if (dh < 2) continue;
            i64 balanced_sum = 0;
            for (i64 j = 0; j < aH; ++j) balanced_sum += comb(floordiv(dh, aH) + (j < mod(dh, aH) ? 1 : 0), 2);
            i64 low = std::max<i64>({1, d - 5, balanced_sum, d - T + Q.at({(int)(21 - d), 4}) - chosen_count});
            i64 other;
            if (!lower_get(lower, (int)(h - 1), (int)aH, z.eh - dh, other)) other = 1000000000LL;
            i64 high = std::min<i64>({T - lower.at({21, 5, (int)(61 - d)}), T - Q.at({(int)(21 - d), 4}), comb(dh, 2), T - other});
            if (aH > 1) high = std::min(high, T - Q.at({(int)(h - 1 - dh), (int)(aH - 1)}));
            for (i64 t = low; t <= high; ++t) R.types.push_back({mask, d, t});
        }
    }
    size_t n = R.types.size();
    auto add = [&](std::vector<i64> row, i64 rhs, const std::string& label) {
        R.A.push_back(std::move(row));
        R.b.push_back(rhs);
        R.labels.push_back(label);
    };
    auto equal = [&](const std::vector<i64>& row, i64 rhs, const std::string& label) {
        add(row, rhs, label + "+");
        std::vector<i64> neg;
        for (i64 x : row) neg.push_back(-x);
        add(neg, -rhs, label + "-");
    };
    equal(std::vector<i64>(n, 1), h, "population");
    std::vector<std::pair<i64, i64>> counts;
    for (i64 d : z.hdeg) {
        auto it = std::find_if(counts.begin(), counts.end(), [&](const auto& p) { return p.first == d; });
        if (it == counts.end()) counts.push_back({d, 1});
        else ++it->second;
    }
    for (const auto& [d, count] : counts) {
        std::vector<i64> row;
        for (const auto& ty : R.types) row.push_back(ty[1] == d ? 1 : 0);
        equal(row, count, "degree" + std::to_string(d));
    }
    {
        std::vector<i64> row;
        for (const auto& ty : R.types) row.push_back(ty[2]);
        equal(row, 3 * T, "triangle_incidence");
    }
    for (i64 v = 0; v < (i64)z.ext.size(); ++v) {
        std::vector<i64> row, inc;
        for (const auto& ty : R.types) {
            row.push_back((ty[0] >> v) & 1);
            inc.push_back((ty[0] >> v & 1) ? ty[2] : 0);
        }
        equal(row, z.ext[v], "neighbor" + std::to_string(v));
        add(inc, z.H_incidence_budgets.at(v), "incidence" + std::to_string(v));
    }
    for (i64 I : z.independent) {
        if (!I) continue;
        i64 cap = 0;
        if (bit_count(I) != 5) {
            bool any = false;
            for (i64 n2 = 0; n2 <= h; ++n2)
                if (Q.at({(int)n2, (int)(5 - bit_count(I))}) <= T) {
                    cap = any ? std::max(cap, n2) : n2;
                    any = true;
                }
            if (!any) throw py::ValueError("max() arg is an empty sequence");
        }
        std::vector<i64> row;
        for (const auto& ty : R.types) row.push_back((ty[0] & I) ? 0 : 1);
        add(row, cap, "independent" + std::to_string(I));
    }
    for (const auto& [I, ys] : z.allowed_unions) {
        std::vector<i64> low, high;
        for (const auto& ty : R.types) {
            low.push_back((ty[0] & I) ? 0 : 1);
            high.push_back((ty[0] & I) ? 1 : 0);
        }
        add(low, h - *std::min_element(ys.begin(), ys.end()), "exactunionlow" + std::to_string(I));
        add(high, *std::max_element(ys.begin(), ys.end()), "exactunionhigh" + std::to_string(I));
    }
    return R;
}

ScalarSystem neighbor_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    return stronger(z, type_constraints(z, lower, Q), Q, compatible_producer, true);
}

ScalarSystem neighbor_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    return stronger(z, type_reconstruct(z, lower, Q), Q, compatible_independent, false);
}

ScalarSystem clique_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    return stronger(z, type_constraints(z, lower, Q), Q, compatible_producer, true, true, false);
}

ScalarSystem attachment_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    return stronger(z, type_constraints(z, lower, Q), Q, compatible_producer, true, true, true);
}

ScalarSystem clique_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q) {   // independent_W287_constraints.necessary_types(clique=True)
    return stronger(z, type_reconstruct(z, lower, Q), Q, compatible_independent, false, true, false);
}

FlowSystem flow_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    return flow_from(z, neighbor_constraints(z, lower, Q), Q, compatible_producer);
}

FlowSystem flow_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    return flow_from(z, neighbor_reconstruct(z, lower, Q), Q, compatible_independent);
}

FlowSystem extend_flow(const FreeCase& z, const Lower& lower, const FloorMap& Q, size_t& base_rows) {
    FlowSystem F = flow_constraints(z, lower, Q);
    base_rows = F.rows.size();
    struct Inc {
        i64 column, neighbor, mult;
    };
    std::vector<std::vector<Inc>> incident(F.types.size());
    for (size_t idx = 0; idx < F.pairs.size(); ++idx) {
        i64 index = (i64)(F.types.size() + idx), left = F.pairs[idx].first, right = F.pairs[idx].second;
        incident[left].push_back({index, right, left == right ? 2 : 1});
        if (left != right) incident[right].push_back({index, left, 1});
    }
    for (i64 index = 0; index < (i64)F.types.size(); ++index) {
        const Type3& ty = F.types[index];
        if (ty.t != 1) continue;
        i64 bearing_degree = ty.d - bit_count(ty.pat);
        py::require(bearing_degree >= 2);
        i64 budget = z.T - Q.at({(int)(21 - ty.d), 4});
        for (i64 threshold = 2; threshold < 6; ++threshold) {
            i64 cap = neighborhood_capacity(bearing_degree, budget, threshold);
            SparseRow row;
            for (const Inc& c : incident[index])
                if (F.types[c.neighbor].t >= threshold) put(row, c.column, c.mult);
            if (row.empty() || cap >= bearing_degree) continue;
            if (cap) put(row, index, -cap);
            F.rows.push_back(row);
            F.rhs.push_back(0);
            F.names.push_back("one_triangle_high_neighbor_" + std::to_string(index) + "_" + std::to_string(threshold));
        }
    }
    return F;
}

std::vector<std::pair<SparseRow, std::string>> independent_capacity_rows(const std::vector<Type3>& types, const std::vector<std::pair<i64, i64>>& pairs,
                                                                         const FreeCase& z, const FloorMap& floors) {
    struct Entry {
        i64 column, incidence, coefficient;
    };
    std::vector<std::vector<Entry>> by_type(types.size());
    for (size_t idx = 0; idx < pairs.size(); ++idx) {
        i64 column = (i64)(types.size() + idx), left = pairs[idx].first, right = pairs[idx].second;
        by_type[left].push_back({column, types[right].t, left == right ? 2 : 1});
        if (left != right) by_type[right].push_back({column, types[left].t, 1});
    }
    std::vector<std::pair<SparseRow, std::string>> extras;
    for (i64 index = 0; index < (i64)types.size(); ++index) {
        const Type3& ty = types[index];
        if (ty.t != 1) continue;
        i64 count = ty.d - bit_count(ty.pat);
        py::require(count >= 2);
        i64 budget = z.T - floors.at({(int)(21 - ty.d), 4});
        for (i64 threshold = 2; threshold < 6; ++threshold) {
            std::vector<i64> feasible;
            for (i64 high = 0; high <= count; ++high) {
                std::vector<i64> required(high, threshold);
                required.insert(required.end(), count - high, 1);
                i64 total = sum(required);
                bool any = false;
                for (size_t a = 0; a < required.size() && !any; ++a)
                    for (size_t b = a + 1; b < required.size() && !any; ++b)
                        any = total - std::min(required[a], required[b]) <= budget;
                if (any) feasible.push_back(high);
            }
            i64 cap = feasible.empty() ? 0 : *std::max_element(feasible.begin(), feasible.end());
            SparseRow row;
            for (const Entry& e : by_type[index])
                if (e.incidence >= threshold) put(row, e.column, e.coefficient);
            if (!row.empty() && cap < count) {
                if (cap) put(row, index, -cap);
                extras.push_back({row, "one_triangle_high_neighbor_" + std::to_string(index) + "_" + std::to_string(threshold)});
            }
        }
    }
    return extras;
}

bool same_row(const SparseRow& a, const SparseRow& b) {
    if (a.size() != b.size()) return false;
    std::vector<std::pair<i64, i64>> x = a, y = b;
    std::sort(x.begin(), x.end());
    std::sort(y.begin(), y.end());
    return x == y;
}

std::string scalar_fingerprint(const std::vector<Type3>& types, const std::vector<std::vector<i64>>& rows, const std::vector<i64>& rhs) {
    return fingerprint(from_types(types), rows, rhs);
}

std::string flow_fingerprint(const std::vector<Type3>& types, const std::vector<std::pair<i64, i64>>& pairs, const std::vector<SparseRow>& rows,
                             const std::vector<i64>& rhs) {
    std::string t = "[[[";
    for (size_t i = 0; i < types.size(); ++i)
        t += std::string(i ? "," : "") + "[" + std::to_string(types[i].pat) + "," + std::to_string(types[i].d) + "," + std::to_string(types[i].t) + "]";
    t += "],[";
    for (size_t i = 0; i < pairs.size(); ++i) t += std::string(i ? "," : "") + "[" + std::to_string(pairs[i].first) + "," + std::to_string(pairs[i].second) + "]";
    t += "]],[";
    for (size_t r = 0; r < rows.size(); ++r) {
        t += r ? ",{" : "{";
        for (size_t c = 0; c < rows[r].size(); ++c)
            t += std::string(c ? "," : "") + "\"" + std::to_string(rows[r][c].first) + "\":" + std::to_string(rows[r][c].second);
        t += "}";
    }
    t += "],[";
    for (size_t i = 0; i < rhs.size(); ++i) t += std::string(i ? "," : "") + std::to_string(rhs[i]);
    t += "]]";
    return util::sha256_hex(t);
}

bool sparse_certificate(const std::vector<SparseRow>& rows, const std::vector<i64>& rhs, size_t width, const js::Value& dual) {
    std::vector<std::vector<i64>> empty(rhs.size());
    if (!certify(empty, rhs, 0, dual)) return false;
    std::vector<py::Q> columns(width);
    for (const js::Value& entry : dual.arr) {
        i64 index = q_to_i64(py::Q::from_integer_string(entry.arr[0].num));
        py::Q value = py::Q::from_integer_string(entry.arr[1].num);
        for (const auto& [column, coefficient] : rows.at(index)) {
            py::require(column >= 0 && (size_t)column < width, "column in range");
            columns[column] += value * py::Q((long)coefficient);
        }
    }
    for (const py::Q& c : columns)
        if (c.sign() < 0) return false;
    return true;
}

}  // namespace d4g
