#include "rules.hpp"

#include <algorithm>
#include <functional>

namespace d4g {

namespace {

using Prof = std::vector<std::pair<i64, int>>;
Degrees profile(const Prof& runs) {   // [7]*3+[6]*11 ... as a list
    Degrees out;
    for (const auto& [value, times] : runs) out.insert(out.end(), times, value);
    return out;
}
Degrees sorted_degrees(const Degrees& d) { return sorted_desc(d); }
bool in_profiles(const Degrees& d, const std::vector<Degrees>& profiles) {
    Degrees s = sorted_degrees(d);
    return std::find(profiles.begin(), profiles.end(), s) != profiles.end();
}
i64 count(const Degrees& d, i64 x) { return count_of(d, x); }
i64 dmax(const Degrees& d) {
    if (d.empty()) throw py::ValueError("max() arg is an empty sequence");
    return *std::max_element(d.begin(), d.end());
}
i64 dmin(const Degrees& d) {
    if (d.empty()) throw py::ValueError("min() arg is an empty sequence");
    return *std::min_element(d.begin(), d.end());
}
i64 choose2(i64 n) { return floordiv(mul(n, n - 1), 2); }
i64 sum_slice(const Degrees& d, size_t a, size_t b) {   // sum(d[a:b]) with Python slice clamping
    i64 s = 0;
    for (size_t i = a; i < std::min(b, d.size()); ++i) s = add(s, d[i]);
    return s;
}

}  // namespace

// ----------------------------------------------------------------------------------------
// graph_frontier.py, class_rules.py

bool anchor_clique_contradiction(i64 edges, const Degrees& degrees, const std::vector<i64>& floors) {
    // groups = Counter(degrees): insertion order is the order of first appearance
    std::vector<std::pair<i64, i64>> groups;
    for (i64 d : degrees) {
        auto it = std::find_if(groups.begin(), groups.end(), [&](const auto& g) { return g.first == d; });
        if (it == groups.end()) groups.push_back({d, 1});
        else ++it->second;
    }
    i64 n = (i64)degrees.size();
    if (n < 3) return false;
    i64 pair_floor = floors.at(n - 2), triple_floor = floors.at(n - 3);
    for (const auto& [a, na] : groups) {
        (void)na;
        for (const auto& [b, nb] : groups) {
            i64 width = nb - (a == b ? 1 : 0);
            if (width <= 0 || a + b + pair_floor - edges < 1) continue;
            bool clique = (2 * b + pair_floor - edges >= 1 || a + 2 * b + triple_floor - edges >= 3);
            if (!clique) continue;
            i64 capacity = b - width;
            i64 remaining = a - width;
            if (std::min(capacity, remaining) < 0) return true;
            for (const auto& [c, nc] : groups) {
                if (c == b || a + b + c + triple_floor - edges < 2) continue;
                i64 outside = nc - (a == c ? 1 : 0);
                i64 forced = std::max<i64>(0, outside - remaining);
                if (forced > capacity) return true;
            }
        }
    }
    return false;
}

i64 triangle_bound(i64 edges, const Degrees& degrees, i64 pair_floor, i64 triple_floor) {
    std::vector<std::pair<i64, i64>> groups;
    for (i64 d : degrees) {
        auto it = std::find_if(groups.begin(), groups.end(), [&](const auto& g) { return g.first == d; });
        if (it == groups.end()) groups.push_back({d, 1});
        else ++it->second;
    }
    i64 impossible = comb((i64)degrees.size(), 3) + 1;
    i64 total = 0;
    for (const auto& [degree, width] : groups) {
        i64 required = 3 * degree + triple_floor - edges;
        if (width >= 3 && required >= 2) {
            i64 missing = required >= 3 ? 0 : floordiv(width, 2);
            total = add(total, sub(comb(width, 3), mul(missing, width - 2)));
        }
    }
    i64 best = total;
    for (const auto& [anchor, anchors] : groups) {
        bool clique = (2 * anchor + pair_floor - edges >= 1 || (anchors >= 3 && 3 * anchor + triple_floor - edges >= 3));
        for (const auto& [degree, width] : groups) {
            if (degree == anchor) continue;
            bool exclusive_clique = anchor + 2 * degree + triple_floor - edges >= 1;
            if (exclusive_clique) best = std::max(best, comb(std::max<i64>(0, width - anchor), 3));
            if (anchors < 2 || !clique || 2 * anchor + degree + triple_floor - edges < 2) continue;
            i64 capacity = anchor - anchors + 1;
            std::vector<i64> alternatives;
            for (i64 full = 0; full <= width; ++full) {
                i64 missed = width - full;
                i64 small = floordiv(missed, anchors), extra = mod(missed, anchors);
                if (width - small > capacity) continue;
                i64 value = add(add(comb(anchors, 3), mul(full, comb(anchors, 2))), mul(missed, comb(anchors - 1, 2)));
                if (exclusive_clique) {
                    for (const auto& [cnt, multiplicity] : {std::make_pair(small, anchors - extra), std::make_pair(small + 1, extra)})
                        value = add(value, mul(multiplicity, add(comb(cnt, 3), mul(anchors - 1, comb(cnt, 2)))));
                }
                alternatives.push_back(value);
            }
            i64 m = alternatives.empty() ? impossible : *std::min_element(alternatives.begin(), alternatives.end());
            best = std::max(best, m);
        }
    }
    return best;
}

i64 induced_triangle_bound(const HullTable& table, i64 edges, const Degrees& degrees, const std::vector<i64>& floors) {
    i64 n = (i64)degrees.size();
    py::require(std::is_sorted(degrees.begin(), degrees.end(), std::greater<i64>()));
    i64 best = 0;
    for (i64 m = 3; m <= std::min<i64>(n, 22); ++m) {
        i64 alpha = -1;
        for (i64 k = 2; k <= std::min<i64>(m, 6); ++k) {
            i64 minimum_removed = sum_slice(degrees, m - k, m);
            if (edges - minimum_removed < floors.at(n - k)) {
                alpha = k - 1;
                break;
            }
        }
        if (alpha < 0) continue;
        i64 total_degrees = sum_slice(degrees, 0, m);
        i64 lower = std::max(balanced(m, alpha, 2), total_degrees - edges);
        i64 upper = std::min({comb(m, 2), floordiv(total_degrees, 2), edges});
        // min over [(table.lower[m,alpha,e], e) for e in range(lower, upper+1)], default (comb(n,3)+1, None)
        i64 value = comb(n, 3) + 1;
        for (i64 e = lower; e <= upper; ++e) {
            auto it = table.lower.find({(int)m, (int)alpha, (int)e});
            if (it == table.lower.end()) throw py::KeyError("table.lower key missing");
            value = std::min(value, it->second);
        }
        if (value > best) best = value;
    }
    return best;
}

i64 deletion_amplified_bound(const HullTable& table, i64 edges, const Degrees& degrees, const std::vector<i64>& floors,
                             int alpha_global) {
    i64 n = (i64)degrees.size();
    if (alpha_global > 5 || n < 3) return 0;
    std::vector<i64> removed;
    for (i64 degree : degrees) {
        i64 v;
        if (!lower_get(table.lower, (int)(n - 1), alpha_global, edges - degree, v)) return comb(n, 3) + 1;
        removed.push_back(v);
    }
    i64 best = 0;
    for (i64 m = 3; m <= std::min<i64>(n, 22); ++m) {
        i64 alpha = std::min<i64>(alpha_global, m);
        for (i64 k = 2; k <= std::min<i64>(m, alpha_global); ++k) {
            if (edges - sum_slice(degrees, m - k, m) < floors.at(n - k)) {
                alpha = k - 1;
                break;
            }
        }
        i64 sd = sum_slice(degrees, 0, m);
        i64 low = std::max({floors.at(m), balanced(m, alpha, 2), sd - edges + floors.at(n - m)});
        i64 high = std::min({comb(m, 2), floordiv(sd, 2), edges - floors.at(n - m)});
        i64 internal = comb(n, 3) + 1;
        for (i64 e = low; e <= high; ++e) {
            auto it = table.lower.find({(int)m, (int)alpha, (int)e});
            if (it == table.lower.end()) throw py::KeyError("table.lower key missing");
            internal = std::min(internal, it->second);
        }
        i64 deletion_sum = 0;
        for (i64 i = 0; i < m && i < (i64)removed.size(); ++i) deletion_sum += removed[i];
        i64 value = std::max(internal, ceildiv(deletion_sum + 3 * internal, m));
        best = std::max(best, value);
    }
    return best;
}

bool equality_clique_contradiction(const HullTable& table, i64 edges, const Degrees& degrees, i64 triangles,
                                   const std::vector<i64>& floors, int alpha_global) {
    i64 n = (i64)degrees.size();
    if (n < 4 || alpha_global > 5) return false;
    std::vector<i64> removed;
    for (i64 d : degrees) {
        i64 v;
        if (!lower_get(table.lower, (int)(n - 1), alpha_global, edges - d, v)) return false;
        removed.push_back(v);
    }
    for (i64 h = 3; h < n; ++h) {
        if (degrees[h - 2] + degrees[h - 1] + floors.at(n - 2) - edges < 1) continue;
        i64 rs = 0;
        for (i64 i = 0; i < h; ++i) rs += removed[i];
        if (rs + 3 * comb(h, 3) != h * triangles) continue;
        std::vector<i64> sizes;
        for (i64 i = 0; i < h; ++i) sizes.push_back(degrees[i] - h + 1);
        i64 sizes_sum = sum(sizes);
        i64 free_ = n - h - sizes_sum;
        bool reason = false;
        if (*std::min_element(sizes.begin(), sizes.end()) < 0 || free_ < 0) {
            reason = true;
        } else {
            std::vector<i64> forced;
            for (i64 s : sizes) forced.push_back(std::max<i64>(0, s - alpha_global + 2));
            i64 total = sum(forced);
            std::vector<i64> slots;
            for (size_t i = 0; i < sizes.size(); ++i) slots.insert(slots.end(), sizes[i], 1 + total - forced[i]);
            slots.insert(slots.end(), free_, total);
            std::sort(slots.begin(), slots.end(), std::greater<i64>());
            py::require((i64)slots.size() == n - h, "slot count");
            for (size_t i = 0; i < slots.size() && h + (i64)i < n; ++i)   // zip(degrees[h:], slots)
                if (degrees[h + i] < slots[i]) reason = true;
            i64 outside = edges - comb(h, 2) - sizes_sum;
            i64 edge_floor = 0;
            for (i64 i = 0; i < h; ++i)
                for (i64 j = i + 1; j < h; ++j) edge_floor += std::max(sizes[i] * forced[j], sizes[j] * forced[i]);
            edge_floor += free_ * total;
            if (outside < edge_floor) reason = true;
        }
        if (reason) return true;
    }
    return false;
}

// ----------------------------------------------------------------------------------------
// rule classes

StructuralRules::StructuralRules(const HullTable& t, const std::vector<i64>& f) : table(t), floors(f) {
    for (int n = 0; n < 23; ++n)
        for (int a : {3, 4}) q[{n, a}] = q_floor(table.lower, n, a);
}

bool StructuralRules::isolated(i64 edges, const Degrees& degrees, i64 T) const {
    (void)edges;
    if (degrees.size() != 22) return false;
    i64 Umax = 0;
    for (i64 d : degrees) Umax += d <= 5 ? 1 : 0;
    i64 Hmin = 22 - Umax;
    for (i64 d : degrees)
        if (q.at({(int)(21 - d), 4}) > T) return true;
    Degrees S;
    for (i64 d : degrees)
        if (q.at({(int)(21 - d), 4}) == T) S.push_back(d);
    for (i64 d : S)
        if (d + 1 > Umax) return true;
    if (q.at({(int)Hmin, 3}) <= T) return false;
    if (S.size() > 2) return true;
    return S.size() == 2 && sum(S) > Umax;
}

bool StructuralRules::clique_bearing(i64 edges, const Degrees& degrees, i64 T) const {
    i64 n = (i64)degrees.size();
    if (n != 22) return false;
    std::vector<i64> removed;
    for (i64 d : degrees) {
        i64 v;
        if (!lower_get(table.lower, (int)(n - 1), 5, edges - d, v)) return false;
        removed.push_back(v);
    }
    for (i64 h = 3; h < n; ++h) {
        if (degrees[h - 2] + degrees[h - 1] + floors.at(n - 2) - edges < 1) continue;
        i64 rs = 0;
        for (i64 i = 0; i < h; ++i) rs += removed[i];
        if (rs + 3 * comb(h, 3) != h * T) continue;
        std::vector<i64> sizes;
        for (i64 i = 0; i < h; ++i) sizes.push_back(degrees[i] - h + 1);
        i64 free_ = n - h - sum(sizes);
        if (*std::min_element(sizes.begin(), sizes.end()) < 0 || free_ < 0) return true;
        i64 outside = T - comb(h, 3);
        std::vector<i64> allowances;
        for (i64 i = 0; i < h; ++i) allowances.push_back(outside - q.at({(int)(n - 1 - degrees[i]), 4}));
        if (*std::min_element(allowances.begin(), allowances.end()) < 0) return true;
        i64 capacity = free_;
        for (size_t i = 0; i < sizes.size(); ++i) capacity += std::min(sizes[i], allowances[i]);
        i64 required = 0;
        for (i64 i = h; i < n; ++i) required += degrees[i] >= 6 ? 1 : 0;
        if (required > capacity) return true;
    }
    return false;
}

bool StructuralRules::k4_nine(i64 edges, const Degrees& degrees, i64 T) const {
    if (degrees.size() != 22 || edges != 61 || T != 9 || dmax(degrees) > 7 || count(degrees, 7) != 4) return false;
    Degrees outside(degrees.begin() + 4, degrees.end());
    i64 eligible = 0;
    for (i64 d : outside) eligible += d >= 5 ? 1 : 0;
    i64 fours = count(outside, 4);
    i64 capacity = 0;
    for (i64 k = 0; k < 3; ++k) capacity = std::max(capacity, eligible + k + std::min(fours, 4 * (4 - 2 * k)));
    return capacity < 16;
}

bool StructuralRules::exclusion(i64 edges, const Degrees& d, i64 T) const {
    return isolated(edges, d, T) || clique_bearing(edges, d, T) || k4_nine(edges, d, T);
}

IsolatedCapacityRule::IsolatedCapacityRule(const HullTable& t, const std::vector<i64>& f) : table(t), floors(f) {
    for (int n = 0; n < 23; ++n)
        for (int a : {3, 4}) q[{n, a}] = q_floor(table.lower, n, a);
}

bool IsolatedCapacityRule::exclusion(i64 edges, const Degrees& d, i64 T) const {
    Degrees key = d;
    key.push_back(edges);
    key.push_back(T);
    auto it = cache.find(key);
    if (it == cache.end()) it = cache.emplace(key, run(edges, d, T)).first;
    return it->second.first;
}

std::pair<bool, std::string> IsolatedCapacityRule::run(i64 edges, const Degrees& degrees, i64 T) const {
    if (degrees.size() != 22) return {false, ""};
    Degrees low;
    for (i64 d : degrees)
        if (d <= 5) low.push_back(d);
    if (low.size() > 10) return {false, "implementation scope: more than10 free candidates"};
    Degrees S;
    for (i64 d : low)
        if (q.at({(int)(21 - d), 4}) == T) S.push_back(d);
    if (S.empty()) return {false, ""};
    for (i64 d : degrees)
        if (q.at({(int)(21 - d), 4}) > T) return {true, "closed-neighborhood triangle floor"};
    if (q.at({(int)(22 - (i64)low.size()), 3}) <= T) return {false, "anchors not forced to be a clique"};
    if (S.size() > 2) return {true, "three triangle-isolated vertices cannot form triangle-free clique"};
    if (S.size() == 2 && dmin(S) < 1) return {true, "zero degree cannot meet other forced-clique anchor"};
    i64 ns = (i64)S.size();
    i64 leaves = ns == 1 ? S[0] : sum(S) - 2;
    i64 fixed_edges = ns == 1 ? S[0] : sum(S) - 1;
    i64 minimum_U = ns + leaves;
    Degrees other = low;
    for (i64 d : S) other.erase(std::find(other.begin(), other.end(), d));   // list.remove: first occurrence
    for (i64 usize = minimum_U; usize <= (i64)low.size(); ++usize) {
        i64 h = 22 - usize;
        std::set<Degrees> seen;
        i64 pick = usize - ns;
        if (pick < 0 || pick > (i64)other.size()) continue;   // combinations(range(m), r) is empty then
        std::vector<int> ids(pick);
        for (int i = 0; i < pick; ++i) ids[i] = i;
        bool more = true;
        while (more) {
            Degrees selected;
            for (int j : ids) selected.push_back(other[j]);
            std::sort(selected.begin(), selected.end());
            if (seen.insert(selected).second) {
                std::set<std::pair<i64, i64>> states = {{0, 0}};
                for (i64 d : selected) {
                    std::vector<std::pair<i64, i64>> choices;
                    for (i64 is_leaf : {0, 1}) {
                        i64 alpha = (ns == 1 && is_leaf) ? 4 : 3;
                        for (i64 k = 0; k <= std::min(h, d - is_leaf); ++k)
                            if (k + q.at({(int)(h - k), (int)alpha}) <= T) choices.push_back({is_leaf, k});
                    }
                    std::set<std::pair<i64, i64>> next;
                    for (const auto& [used, total] : states)
                        for (const auto& [a, k] : choices)
                            if (used + a <= leaves) next.insert({used + a, total + k});
                    states = next;
                    if (states.empty()) break;
                }
                i64 Udegree = sum(S) + sum(selected);
                for (const auto& [used, cross] : states) {
                    if (used != leaves) continue;
                    i64 twice_U = Udegree - cross;
                    if (twice_U < 0 || twice_U % 2) continue;
                    i64 EU = twice_U / 2;
                    if (EU < std::max(fixed_edges, floors.at(usize)) || EU > floordiv(usize * usize, 4)) continue;
                    i64 EH = edges - EU - cross;
                    if (!(floors.at(h) <= EH && EH <= comb(h, 2))) continue;
                    i64 lowerH;
                    if (!lower_get(table.lower, (int)h, 4, EH, lowerH)) lowerH = 1000000000LL;
                    if (lowerH > T) continue;
                    return {false, "necessary integer allocation survives"};
                }
            }
            // next combination of ids in lexicographic order
            int i = (int)pick - 1;
            while (i >= 0 && ids[i] == (int)other.size() - (int)pick + i) --i;
            if (i < 0) {
                more = false;
            } else {
                ++ids[i];
                for (int j = i + 1; j < (int)pick; ++j) ids[j] = ids[j - 1] + 1;
            }
        }
    }
    return {true, "all necessary triangle-bearing neighborhood allocations excluded"};
}

CliqueAttachmentRule::CliqueAttachmentRule(const HullTable& t, const std::vector<i64>& f) : table(t), floors(f) {
    for (int n = 0; n < 23; ++n) q.push_back(q_floor(table.lower, n, 4));
}

bool CliqueAttachmentRule::exclusion(i64 edges, const Degrees& degrees, i64 T) const {
    i64 n = (i64)degrees.size();
    if (n != 22) return false;
    std::vector<i64> removed;
    for (i64 d : degrees) {
        i64 v;
        if (!lower_get(table.lower, 21, 5, edges - d, v)) return false;
        removed.push_back(v);
    }
    for (i64 h = 3; h < n; ++h) {
        if (degrees[h - 2] + degrees[h - 1] + floors.at(20) - edges < 1) continue;
        i64 rs = 0;
        for (i64 i = 0; i < h; ++i) rs += removed[i];
        if (rs + 3 * comb(h, 3) != h * T) continue;
        i64 attached = 0;
        for (i64 i = 0; i < h; ++i) attached += degrees[i] - h + 1;
        i64 inc = comb(h - 1, 2);
        i64 eligible = 0;
        for (i64 i = h; i < n; ++i) eligible += (T - q.at(21 - degrees[i]) >= inc) ? 1 : 0;
        if (attached > eligible) return true;
    }
    return false;
}

// ----------------------------------------------------------------------------------------
// module-level exclusion functions

bool universal11(i64, const Degrees& d, i64 T) { return d.size() == 22 && T <= 10; }
bool universal10(i64, const Degrees& d, i64 T) { return d.size() == 22 && T <= 9; }
bool no62t11(i64 e, const Degrees& d, i64 T) { return d.size() == 22 && e == 62 && T == 11 && dmax(d) <= 8; }
bool no61t11(i64 e, const Degrees& d, i64 T) { return d.size() == 22 && e == 61 && T == 11 && dmax(d) <= 7; }
bool no61t10(i64 e, const Degrees& d, i64 T) { return d.size() == 22 && e == 61 && T == 10 && dmax(d) <= 7; }

bool w293t14(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 4}, {6, 11}, {5, 2}, {4, 3}, {3, 2}});
    return e == 61 && T == 14 && sorted_degrees(d) == P;
}
bool w282t12(i64 e, const Degrees& d, i64 T) {
    static const std::vector<Degrees> P = {profile({{6, 14}, {5, 6}, {4, 2}}),
                                           profile({{7, 1}, {6, 11}, {5, 9}, {4, 1}}),
                                           profile({{7, 2}, {6, 8}, {5, 12}})};
    return e == 61 && T == 12 && in_profiles(d, P);
}
bool e62t12eight(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{8, 1}, {7, 7}, {6, 5}, {5, 1}, {4, 8}});
    return e == 62 && T == 12 && sorted_degrees(d) == P;
}
bool degree3t14(i64, const Degrees& d, i64 T) {
    if (T != 14 || d.size() != 22) return false;
    i64 n3 = count(d, 3), high = 0;
    for (i64 x : d) high += x >= 6 ? 1 : 0;
    return (n3 >= 3 && high >= 15) || (n3 == 2 && count(d, 4) == 4 && count(d, 5) == 0 && high == 16);
}
bool easy288t13(i64 e, const Degrees& d, i64 T) {
    static const std::vector<Degrees> P = {profile({{7, 2}, {6, 14}, {4, 6}}), profile({{7, 4}, {6, 8}, {5, 6}, {4, 4}})};
    return e == 61 && T == 13 && in_profiles(d, P);
}
bool typed288t13(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 11}, {5, 3}, {4, 5}});
    return e == 61 && T == 13 && sorted_degrees(d) == P;
}
bool w283t12(i64 e, const Degrees& d, i64 T) {
    static const std::vector<Degrees> P = {profile({{6, 15}, {5, 4}, {4, 3}}), profile({{7, 1}, {6, 12}, {5, 7}, {4, 2}}),
                                           profile({{7, 2}, {6, 9}, {5, 10}, {4, 1}}), profile({{7, 3}, {6, 6}, {5, 13}})};
    return e == 61 && T == 12 && in_profiles(d, P);
}
bool w289t13(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 12}, {5, 1}, {4, 6}});
    return e == 61 && T == 13 && sorted_degrees(d) == P;
}
bool many4(i64, const Degrees& d, i64 T) {
    if (!(T == 11 && d.size() == 22 && count(d, 4) >= 6)) return false;
    i64 high = 0;
    for (i64 x : d) high += x >= 6 ? 1 : 0;
    return high >= 9;
}
bool frontier12(i64 e, const Degrees& d, i64 T) {
    static const std::vector<Degrees> P = {
        profile({{6, 16}, {5, 2}, {4, 4}}), profile({{6, 17}, {4, 5}}), profile({{7, 1}, {6, 14}, {5, 3}, {4, 4}}),
        profile({{7, 1}, {6, 15}, {5, 1}, {4, 5}}), profile({{7, 2}, {6, 13}, {5, 2}, {4, 5}}),
        profile({{7, 2}, {6, 14}, {4, 6}}), profile({{7, 3}, {6, 11}, {5, 3}, {4, 5}}),
        profile({{7, 3}, {6, 12}, {5, 1}, {4, 6}}),
        profile({{7, 3}, {6, 10}, {5, 5}, {4, 4}}), profile({{7, 2}, {6, 12}, {5, 4}, {4, 4}})};
    if (e != 61 || T != 12 || d.size() != 22 || sum(d) != 122 || dmin(d) < 4 || dmax(d) > 7) return false;
    if (count(d, 7) == 4 && count(d, 5) + count(d, 6) < 16) return true;
    return in_profiles(d, P);
}
bool three12(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 9}, {5, 7}, {4, 3}});
    return e == 61 && T == 12 && sorted_degrees(d) == P;
}
bool direct12(i64 e, const Degrees& d, i64 T) {
    return e == 61 && T == 12 && d.size() == 22 && dmin(d) >= 4 && dmax(d) == 7 && count(d, 7) == 4;
}
bool next12(i64 e, const Degrees& d, i64 T) {
    static const std::vector<Degrees> P = {
        profile({{7, 2}, {6, 11}, {5, 6}, {4, 3}}), profile({{7, 3}, {6, 8}, {5, 9}, {4, 2}}),
        profile({{7, 1}, {6, 13}, {5, 5}, {4, 3}}), profile({{7, 2}, {6, 10}, {5, 8}, {4, 2}}),
        profile({{7, 3}, {6, 7}, {5, 11}, {4, 1}})};
    return e == 61 && T == 12 && in_profiles(d, P);
}
bool four13(i64 e, const Degrees& d, i64 T) {
    return e == 61 && T == 13 && d.size() == 22 && dmin(d) >= 4 && dmax(d) == 7 && count(d, 7) == 4 &&
           count(d, 5) + count(d, 6) < 14;
}
bool k4next(i64 e, const Degrees& d, i64 T) {
    if (e != 61 || (T != 11 && T != 12) || d.size() != 22 || sum(d) != 122 || dmax(d) > 7 || count(d, 7) != 4) return false;
    i64 n6 = count(d, 6), n5 = count(d, 5);
    i64 v = T == 11 ? std::max({n6 + n5, n6 + 1 + std::min<i64>(n5, 8), n6 + 2}) : n6 + n5 + 4;
    return v < 16;
}
bool few5(i64 e, const Degrees& d, i64 T) {
    if (e != 61 || T != 11 || d.size() != 22 || dmin(d) < 4 || dmax(d) > 7) return false;
    i64 n4 = count(d, 4), n5 = count(d, 5);
    return n4 > 0 && n5 <= 3 && n4 + 3 * n5 <= 10;
}
bool new_rule(i64 e, const Degrees& d, i64 T) { return d.size() == 22 && e == 61 && dmax(d) <= 7 && (T == 6 || T == 7); }
bool free_rule(i64, const Degrees& d, i64 T) {
    if (d.size() != 22 || T != 8) return false;
    i64 n3 = count(d, 3), u = 0;
    for (i64 x : d) u += x <= 5 ? 1 : 0;
    return n3 > 0 && u <= 5 && n3 > u - 3;
}
bool isolated_rule(i64, const Degrees& d, i64 T) {
    if (d.size() != 22 || T != 8) return false;
    i64 n3 = count(d, 3), u = 0;
    for (i64 x : d) u += x <= 5 ? 1 : 0;
    return (22 - u >= 13) && (n3 > 2 || (n3 == 2 && u < 6));
}
bool two_fives(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 4}, {6, 12}, {5, 2}, {3, 4}});
    return e == 61 && T == 9 && d == P;
}

static bool incidence_allocation(i64 e, const Degrees& degrees, i64 T, bool strict_u) {
    // t8_incidence_allocation (strict_u == false) and e61_t8_impossibility (strict_u == true)
    if (e != 61 || T != 8 || degrees.size() != 22) return false;
    if (dmin(degrees) < 4 || dmax(degrees) > 7) return true;
    i64 n4 = count(degrees, 4), n5 = count(degrees, 5), n6 = count(degrees, 6), n7 = count(degrees, 7);
    for (i64 a6 = 0; a6 <= n6; ++a6) {
        i64 A = n7 + a6;
        if (A > 3) continue;
        for (i64 b3 = 0; b3 <= (strict_u ? std::min<i64>(n5, 3) : n5); ++b3) {
            for (i64 b2 = 0; b2 <= n5 - b3; ++b2) {
                i64 h2 = A + b2, H = h2 + b3, u = h2 + 2 * b3 - 2;
                if (strict_u) {
                    if (u < 6 || u > n4 + n5 - b2 - b3) continue;
                } else {
                    if (u < 0 || u > n4 + n5 - b2 - b3) continue;
                }
                if (n7 >= 2 && H > 3) continue;
                if (n7 >= 1 && b3 > 0 && H > 3) continue;
                if (strict_u && n7 >= 1 && b3 == 0 && h2 > 6) continue;
                if (b3 && (choose2(b3 - 1) + (b3 - 1) * h2 + choose2(A) > 3)) continue;
                if (A && choose2(A - 1) + (A - 1) * b3 + choose2(b3) > 2) continue;
                if (b2 && choose2(b3) > 2) continue;
                if (b3 && b3 - 1 + h2 > 5) continue;
                for (i64 z5 = 0; z5 <= std::min(u, n5 - b2 - b3); ++z5) {
                    i64 z4 = u - z5;
                    if (!(0 <= z4 && z4 <= n4)) continue;
                    i64 internal_min = floordiv(3 * z4 + 2 * z5 + 1, 2);
                    if (internal_min > floordiv(u * u, 4)) continue;
                    if (z4 && u < 4) continue;
                    if (z5 && u < 3) continue;
                    i64 free_degree = 4 * z4 + 5 * z5;
                    i64 needed = 2 * (n4 - z4) + (n5 - z5 - b2 - b3) + (n6 - a6);
                    if (needed > free_degree - 2 * internal_min) continue;
                    return false;
                }
            }
        }
    }
    return true;
}
bool t8(i64 e, const Degrees& d, i64 T) { return incidence_allocation(e, d, T, false); }
bool no_t8(i64 e, const Degrees& d, i64 T) { return incidence_allocation(e, d, T, true); }

bool k4_seed(i64 e, const Degrees& d, i64 T) {
    static const Degrees PROFILE = profile({{7, 4}, {6, 12}, {5, 2}, {3, 4}});
    if (e != 61 || T != 10 || d.size() != 22 || dmax(d) > 7 || count(d, 7) != 4) return false;
    Degrees outside(d.begin() + 4, d.end());
    i64 b = 0;
    for (i64 x : outside) b += x >= 5 ? 1 : 0;
    i64 c = count(outside, 4);
    i64 best = 0;
    for (i64 k = 0; k < 3; ++k) best = k == 0 ? b + k + std::min(c, 4 * (4 - 2 * k)) : std::max(best, b + k + std::min(c, 4 * (4 - 2 * k)));
    return best < 16 || d == PROFILE;
}
bool t9free(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 11}, {5, 5}, {4, 1}, {3, 2}});
    return e == 61 && T == 9 && sorted_degrees(d) == P;
}
bool fourlow(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 14}, {5, 1}, {3, 4}});
    return e == 61 && T == 10 && sorted_degrees(d) == P;
}
bool twofours(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 4}, {6, 12}, {5, 1}, {4, 2}, {3, 3}});
    return e == 61 && T == 10 && sorted_degrees(d) == P;
}
bool t9two(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 10}, {5, 7}, {3, 2}});
    return e == 61 && T == 9 && sorted_degrees(d) == P;
}
bool t9one(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 11}, {5, 4}, {4, 3}, {3, 1}});
    return e == 61 && T == 9 && sorted_degrees(d) == P;
}
bool t9six(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 12}, {5, 1}, {4, 6}});
    return e == 61 && T == 9 && sorted_degrees(d) == P;
}
bool t10clique(i64 e, const Degrees& d, i64 T) {
    static const Degrees SPECIAL = profile({{7, 4}, {6, 12}, {4, 4}, {3, 2}});
    if (e != 61 || T != 10 || d.size() != 22 || sum(d) != 122 || dmin(d) < 3 || dmax(d) > 7) return false;
    i64 n3 = count(d, 3);
    i64 mid = 0;
    for (i64 x : d) mid += (x == 4 || x == 5) ? 1 : 0;
    return n3 >= 4 || (n3 == 3 && (mid <= 2 || count(d, 7) == 4)) || sorted_degrees(d) == SPECIAL;
}
bool two288(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 2}, {6, 12}, {5, 6}, {3, 2}});
    return e == 61 && T == 9 && sorted_degrees(d) == P;
}
bool catalog_profiles(i64 e, const Degrees& d, i64 T) {
    static const std::vector<Degrees> P = {profile({{7, 3}, {6, 10}, {5, 6}, {4, 2}, {3, 1}}),
                                           profile({{7, 3}, {6, 11}, {5, 3}, {4, 5}})};
    return e == 61 && T == 9 && in_profiles(d, P);
}
bool forcedlow(i64 e, const Degrees& degrees, i64 T) {
    static const i64 OUTSIDE[8] = {0, 0, 0, 9, 7, 5, 4, 3};   // {3:9, 4:7, 5:5, 6:4, 7:3}
    static const Degrees SIX_FOURS = profile({{7, 2}, {6, 14}, {4, 6}});
    if (e != 61 || (T != 9 && T != 10) || degrees.size() != 22 || sum(degrees) != 122 || dmin(degrees) < 3 || dmax(degrees) > 7)
        return false;
    unsigned adj[22] = {0};
    for (int u = 0; u < 22; ++u)
        for (int v = u + 1; v < 22; ++v)
            if (degrees[u] + degrees[v] <= 7 || degrees[u] + degrees[v] >= 14) {
                adj[u] |= 1u << v;
                adj[v] |= 1u << u;
            }
    for (int i = 0; i < 22; ++i)
        if (bit_count(adj[i]) > degrees[i]) return true;
    std::vector<unsigned> triangles;
    for (int u = 0; u < 22; ++u)
        for (int v = u + 1; v < 22; ++v)
            for (int w = v + 1; w < 22; ++w)
                if ((adj[u] >> v & 1) && (adj[u] >> w & 1) && (adj[v] >> w & 1)) triangles.push_back((1u << u) | (1u << v) | (1u << w));
    for (int v = 0; v < 22; ++v) {
        i64 hit = 0;
        unsigned closed = (1u << v) | adj[v];
        for (unsigned tri : triangles) hit += (tri & closed) ? 1 : 0;
        if (hit > T - OUTSIDE[degrees[v]]) return true;
    }
    if (T == 9 && count(degrees, 3) == 1 && count(degrees, 4) == 3) {
        i64 ge6 = 0;
        for (i64 x : degrees) ge6 += x >= 6 ? 1 : 0;
        if (ge6 >= 14) return true;
    }
    return T == 9 && sorted_degrees(degrees) == SIX_FOURS;
}
bool aggregate286(i64 e, const Degrees& d, i64 T) {
    static const Degrees P = profile({{7, 3}, {6, 9}, {5, 7}, {4, 3}});
    return e == 61 && T == 9 && sorted_degrees(d) == P;
}
bool newk4(i64 e, const Degrees& d, i64 T) {
    if (e != 61 || T != 10 || d.size() != 22 || sum(d) != 122 || dmax(d) > 7 || count(d, 7) != 4) return false;
    i64 n6 = count(d, 6), n5 = count(d, 5);
    return std::max({n6 + n5, n6 + 1 + std::min<i64>(n5, 8), n6 + 2}) < 16;
}

}  // namespace d4g
