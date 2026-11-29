// Step 25, shared part: the covers of the T12, E61 and W288/W289 families, the case and matrix hashes, and the integer
// Farkas certificate checks (the Python of t12_frontier_cover.py, t12_complete_freepart_cover.py, t12_seed8_freepart_cover.py,
// e61_t11_freepart_cover.py, t13_W288_three_anchor_cover.py, t13_W289_freepart_cover.py and the checks that the rule
// modules repeat).
#include <algorithm>
#include <cstdlib>
#include <unordered_map>

#include "cnfb.hpp"
#include "jx.hpp"
#include "proc.hpp"
#include "s25.hpp"

namespace d4g {
namespace s25 {

#define CK(...) ::py::require(static_cast<bool>((__VA_ARGS__)), std::string("assertion failed: ") + #__VA_ARGS__)

Ctx::Ctx() : P(paths()), cat(load_catalog()), t6(make_table("v6")), t7(make_table("v7")), t8(make_table("v8")), old(make_table("unseeded")) {
    floors = hereditary();
    floors.resize(23);   // census.hereditary()[:23]
    compiler = find_compiler();
}
std::string find_compiler() {
    const char* cxx = std::getenv("CXX");
    if (cxx && *cxx) return cxx;
    for (const char* name : {"g++", "c++", "clang++"})
        if (!which(name).empty()) return name;
    return "";
}
std::string Ctx::data(const char* name) const { return util::join(P.cont, name); }
std::string Ctx::root(const char* name) const { return util::join(util::join(P.tree, "continuation_20261124/root"), name); }

FloorMap minima(const Lower& lower) {
    FloorMap m;
    for (int n = 0; n < 23; ++n)
        for (int a = 1; a <= 5; ++a) m[{n, a}] = q_floor(lower, n, a);
    return m;
}

i64 lower_at(const Lower& lower, int n, int a, i64 e) {
    if (e < INT32_MIN || e > INT32_MAX) throw py::KeyError("lower key out of range");
    auto it = lower.find({n, a, (int)e});
    if (it == lower.end()) throw py::KeyError("(" + std::to_string(n) + ", " + std::to_string(a) + ", " + std::to_string(e) + ")");
    return it->second;
}

bool counts_equal(const OrderedCounter& c, const std::vector<std::pair<std::string, i64>>& want) {
    if (c.items.size() != want.size()) return false;
    for (const auto& [k, v] : want)
        if (!c.has(k) || c.get(k) != v) return false;
    return true;
}

namespace {

std::vector<i64> popcounts(const std::vector<unsigned>& adj) {
    std::vector<i64> ds;
    for (unsigned a : adj) ds.push_back(bit_count(a));
    return ds;
}

// [s for s in range(1 << u) if s and all(not (adj[v] & s) for v in range(u) if s >> v & 1)]
std::vector<i64> independent_sets(const std::vector<unsigned>& adj, int u) {
    std::vector<i64> out;
    for (unsigned s = 1; s < (1u << u); ++s) {
        bool ok = true;
        for (int v = 0; v < u && ok; ++v)
            if ((s >> v & 1) && (adj[v] & s)) ok = false;
        if (ok) out.push_back(s);
    }
    return out;
}

struct Ks {
    i64 r, mx, sm;
};
Ks ks_of(i64 I, int u, const std::vector<i64>& ext) {
    Ks k{0, 0, 0};
    bool first = true;
    for (int v = 0; v < u; ++v)
        if (I >> v & 1) {
            i64 x = ext[v];
            k.r += x > 0 ? 1 : 0;
            k.sm += x;
            if (first || x > k.mx) k.mx = x;
            first = false;
        }
    if (first) throw py::ValueError("max() arg is an empty sequence");
    return k;
}

void check_q_floors(const FloorMap& Q) {
    CK(Q.at({14, 4}) == 4 && Q.at({15, 4}) == 7 && Q.at({16, 4}) == 9 && Q.at({17, 4}) == 11 && Q.at({18, 4}) == 14);
}

}  // namespace

Cover cover_t12(const Ctx& C, const Lower& lower, int umax) {
    Cover R;
    R.Q = minima(lower);
    const FloorMap& Q = R.Q;
    check_q_floors(Q);
    std::unordered_map<i64, bool> cache;
    auto union_ok = [&](i64 h, i64 a, i64 r, i64 lo, i64 hi) -> bool {
        i64 key = (((h * 32 + a) * 32 + r) * 32 + lo) * 64 + hi;
        auto it = cache.find(key);
        if (it != cache.end()) return it->second;
        bool ok = false;
        i64 w = std::min<i64>(3, r);
        for (i64 y = lo; y <= hi; ++y) {
            i64 hit = r == 0 ? 0 : floordiv(y + w - 1, w);
            if (hit + Q.at({(int)(h - y), (int)(5 - a)}) <= 12 && (a != 4 || h - y <= 4)) { ok = true; break; }
        }
        cache[key] = ok;
        return ok;
    };
    for (int u = 1; u <= umax; ++u) {
        i64 h = 22 - u;
        const auto& graphs = C.cat.levels.at(u).graphs;
        for (i64 gi = 0; gi < (i64)graphs.size(); ++gi) {
            const auto& adj = graphs[gi];
            ++R.counts["catalog_graphs"];
            std::vector<i64> ds = popcounts(adj);
            if (*std::min_element(ds.begin(), ds.end()) < 2) { ++R.counts["minimum_degree_rejected"]; continue; }
            std::vector<i64> independent = independent_sets(adj, u);
            std::vector<int> eligible;
            for (int v = 0; v < u; ++v)
                if (ds[v] >= 3) eligible.push_back(v);
            for (i64 mask = 0; mask < (1LL << eligible.size()); ++mask) {
                ++R.counts["assignments"];
                std::vector<i64> ambient(u, 5), ext(u);
                for (size_t j = 0; j < eligible.size(); ++j)
                    if (mask >> j & 1) ambient[eligible[j]] = 4;
                for (int v = 0; v < u; ++v) ext[v] = ambient[v] - ds[v];
                bool rejected = false;
                for (i64 I : independent) {
                    Ks k = ks_of(I, u, ext);
                    if (!union_ok(h, bit_count(I), k.r, k.mx, std::min(h, k.sm))) {
                        ++R.counts["union_rejected"];
                        rejected = true;
                        break;
                    }
                }
                if (!rejected) {
                    Z z;
                    z.u = u; z.h = h; z.catalog_graph = gi;
                    z.ambient = ambient; z.ext = ext; z.degrees_U = ds; z.independent = independent;
                    R.cases.push_back(std::move(z));
                    ++R.counts["cases"];
                }
            }
        }
    }
    return R;
}

void assert_cover_frontier(const Cover& c) {
    CK(c.counts.get("assignments") == 126215 && c.counts.get("union_rejected") == 124988 && c.cases.size() == 1227);
}
void assert_cover_complete(const Cover& c) {
    CK(counts_equal(c.counts, {{"catalog_graphs", 1029}, {"minimum_degree_rejected", 352}, {"assignments", 319303}, {"cases", 1366}, {"union_rejected", 317937}}));
}
void assert_cover_seed8(const Cover& c) {
    CK(counts_equal(c.counts, {{"catalog_graphs", 1029}, {"minimum_degree_rejected", 352}, {"assignments", 319303}, {"cases", 1358}, {"union_rejected", 317945}}));
}

std::vector<i64> eligible_cases(const Cover& c, const std::vector<i64>& profile, Kind kind) {
    CK(profile.size() == 22 && sum(profile) == 122 && *std::min_element(profile.begin(), profile.end()) >= 4 &&
       *std::max_element(profile.begin(), profile.end()) <= 7);
    i64 n4 = count_of(profile, 4), n5 = count_of(profile, 5);
    if (kind == Kind::Frontier) CK(n4 > 0 && n4 + n5 <= 10);
    if (kind == Kind::Complete) CK(n4 > 0);
    std::vector<i64> ids;
    for (i64 i = 0; i < (i64)c.cases.size(); ++i)
        if (count_of(c.cases[i].ambient, 4) <= n4 && count_of(c.cases[i].ambient, 5) <= n5) ids.push_back(i);
    return ids;
}

Z enrich_t12(const Ctx& C, const Z& c, const std::vector<i64>& profile) {
    Z z = c;
    const auto& adj = C.cat.levels.at(z.u).graphs.at(z.catalog_graph);
    z.u_edges.clear();
    for (i64 a = 0; a < z.u; ++a)
        for (i64 b = a + 1; b < z.u; ++b)
            if (adj[a] >> b & 1) z.u_edges.push_back({a, b});
    z.hdeg = profile;
    for (i64 d : z.ambient) {
        auto it = std::find(z.hdeg.begin(), z.hdeg.end(), d);
        if (it == z.hdeg.end()) throw py::ValueError("list.remove(x): x not in list");
        z.hdeg.erase(it);
    }
    z.independent.insert(z.independent.begin(), 0);
    i64 zero = 0;
    for (i64 v = 0; v < z.u; ++v)
        if (z.ext[v] == 0) zero |= 1LL << v;
    i64 best = 0;
    for (i64 s : z.independent)
        if ((s & zero) == s) best = std::max<i64>(best, bit_count(s));
    z.alphaH = 5 - best;
    z.T = 12;
    z.eh = 61 - (i64)z.u_edges.size() - sum(z.ext);
    z.H_incidence_budgets.clear();
    for (i64 d : z.ambient) z.H_incidence_budgets.push_back(1 + 2 * (d == 5 ? 1 : 0));
    return z;
}

TypeCase type_case(const Z& z) {
    TypeCase t;
    t.u = z.u; t.h = z.h; t.alphaH = z.alphaH; t.T = z.T; t.eh = z.eh;
    t.ambient = z.ambient; t.ext = z.ext; t.hdeg = z.hdeg; t.independent = z.independent;
    t.H_incidence_budgets = z.H_incidence_budgets; t.u_edges = z.u_edges;
    return t;
}

namespace {
std::string compact_sorted(const js::Value& v) {
    js::DumpOptions o;
    o.sort_keys = true;
    o.compact = true;
    return js::dump(v, o);
}
}  // namespace

std::string canonical_z(const Z& z) {
    js::Value c = jv::obj();
    c.set("u", jv::i(z.u));
    c.set("h", jv::i(z.h));
    c.set("catalog_graph", jv::i(z.catalog_graph));
    c.set("ambient", jv::ints(z.ambient));
    c.set("ext", jv::ints(z.ext));
    c.set("degrees_U", jv::ints(z.degrees_U));
    c.set("independent", jv::ints(z.independent));
    js::Value ed = jv::arr();
    for (const auto& [a, b] : z.u_edges) ed.push(jv::ints({a, b}));
    c.set("u_edges", ed);
    c.set("hdeg", jv::ints(z.hdeg));
    c.set("T", jv::i(z.T));
    c.set("alphaH", jv::i(z.alphaH));
    c.set("eh", jv::i(z.eh));
    c.set("H_incidence_budgets", jv::ints(z.H_incidence_budgets));
    return compact_sorted(c);
}

TypeSystem constraints_t12(const Z& z, const Lower& lower, const FloorMap& Q, Kind kind) {
    if (kind == Kind::Frontier) CK(z.T == 12 && z.h >= 12);
    return t12_constraints(type_case(z), lower, Q);
}

// ---------------------------------------------------------------------------------------
// e61_t11_freepart_cover.enumerate_cases

Cover cover_e61(const Ctx& C, const Lower& lower) {
    Cover R;
    R.Q = minima(lower);
    const FloorMap& Q = R.Q;
    check_q_floors(Q);
    std::map<std::array<i64, 5>, std::vector<i64>> cache;
    auto allowed_union_sizes = [&](i64 h, i64 a, i64 r, i64 low, i64 high) -> const std::vector<i64>& {
        std::array<i64, 5> key = {h, a, r, low, high};
        auto it = cache.find(key);
        if (it != cache.end()) return it->second;
        std::vector<i64> ys;
        i64 width = std::min<i64>(3, r);
        for (i64 y = low; y <= high; ++y) {
            i64 hit = r == 0 ? 0 : floordiv(y + width - 1, width);
            if (hit + Q.at({(int)(h - y), (int)(5 - a)}) <= 11 && (a != 4 || h - y <= 4)) ys.push_back(y);
        }
        return cache.emplace(key, std::move(ys)).first->second;
    };
    for (int u = 1; u <= 13; ++u) {
        i64 h = 22 - u;
        const auto& graphs = C.cat.levels.at(u).graphs;
        for (i64 gi = 0; gi < (i64)graphs.size(); ++gi) {
            const auto& adj = graphs[gi];
            ++R.counts["catalog_graphs"];
            std::vector<i64> ds = popcounts(adj);
            if (*std::min_element(ds.begin(), ds.end()) < 3) { ++R.counts["minimum_degree_rejected"]; continue; }
            CK(*std::max_element(ds.begin(), ds.end()) <= 4);
            std::vector<i64> independent = independent_sets(adj, u);
            std::vector<int> fours;
            for (int v = 0; v < u; ++v)
                if (ds[v] == 4) fours.push_back(v);
            for (i64 mask = 0; mask < (1LL << fours.size()); ++mask) {
                ++R.counts["degree_assignments"];
                std::vector<i64> ambient(u, 5), ext(u);
                for (size_t j = 0; j < fours.size(); ++j)
                    if (mask >> j & 1) ambient[fours[j]] = 4;
                for (int v = 0; v < u; ++v) ext[v] = ambient[v] - ds[v];
                std::vector<std::pair<i64, std::vector<i64>>> allowed;
                bool rejected = false;
                for (i64 I : independent) {
                    Ks k = ks_of(I, u, ext);
                    const std::vector<i64>& ys = allowed_union_sizes(h, bit_count(I), k.r, k.mx, std::min(h, k.sm));
                    if (ys.empty()) { ++R.counts["independent_union_rejected"]; rejected = true; break; }
                    allowed.push_back({I, ys});
                }
                if (!rejected) {
                    Z z;
                    z.u = u; z.h = h; z.catalog_graph = gi;
                    z.ambient = ambient; z.ext = ext; z.degrees_U = ds; z.independent = independent; z.allowed = std::move(allowed);
                    R.cases.push_back(std::move(z));
                    ++R.counts["cases"];
                }
            }
        }
    }
    const std::vector<std::pair<i64, i64>> want = {{8, 178}, {10, 268}, {10, 281}, {10, 299}, {10, 312}, {11, 33}, {11, 61}, {12, 0}};
    CK(R.cases.size() == want.size());
    for (size_t i = 0; i < want.size(); ++i) CK(R.cases[i].u == want[i].first && R.cases[i].catalog_graph == want[i].second);
    for (const Z& z : R.cases) CK(z.ambient == std::vector<i64>(z.u, 5));
    return R;
}

// ---------------------------------------------------------------------------------------
// t13_W288_three_anchor_cover.cover and t13_W289_freepart_cover.cover

namespace {
Cover13 cover13(const Ctx& C, const Lower& lower, bool w289) {
    Cover13 R;
    R.Q = minima(lower);
    const FloorMap& Q = R.Q;
    std::vector<i64> profile;
    auto rep = [&](i64 d, int n) { for (int i = 0; i < n; ++i) profile.push_back(d); };
    if (w289) { rep(7, 3); rep(6, 12); rep(5, 1); rep(4, 6); }
    else { rep(7, 3); rep(6, 11); rep(5, 3); rep(4, 5); }
    const int umax = w289 ? 7 : 8;
    const i64 max_fours = w289 ? 6 : 5;
    for (int u = 1; u <= umax; ++u) {
        i64 h = 22 - u;
        const auto& graphs = C.cat.levels.at(u).graphs;
        for (i64 gi = 0; gi < (i64)graphs.size(); ++gi) {
            const auto& adj = graphs[gi];
            std::vector<i64> ds = popcounts(adj);
            std::vector<i64> ind = independent_sets(adj, u);
            auto assignment = [&](const std::vector<i64>& ambient) {
                if (count_of(ambient, 4) > max_fours) return;
                ++R.counts["assignments"];
                std::vector<i64> ext(u);
                for (int v = 0; v < u; ++v) ext[v] = ambient[v] - ds[v];
                bool bad = false;
                for (int v = 0; v < u; ++v)
                    if (ext[v] < 0 || ext[v] > (ambient[v] == 5 ? 4 : 2)) bad = true;
                if (bad) { ++R.counts["degree_rejected"]; return; }
                std::vector<std::pair<i64, std::vector<i64>>> allowed;
                for (i64 I : ind) {
                    Ks k = ks_of(I, u, ext);
                    i64 a = bit_count(I), w = std::min<i64>(3, k.r);
                    std::vector<i64> ys;
                    for (i64 y = k.mx; y <= std::min(h, k.sm); ++y) {
                        i64 hit = k.r == 0 ? 0 : floordiv(y + w - 1, w);
                        if (hit + Q.at({(int)(h - y), (int)(5 - a)}) <= 13 && (a != 4 || h - y <= 4)) ys.push_back(y);
                    }
                    if (ys.empty()) { ++R.counts["union_rejected"]; return; }
                    allowed.push_back({I, ys});
                }
                FreeCase fc;
                fc.u = u; fc.h = h; fc.catalog_graph = gi;
                fc.ambient = ambient; fc.ext = ext; fc.degrees_U = ds;
                fc.independent.push_back(0);
                for (i64 s : ind) fc.independent.push_back(s);
                fc.allowed_unions = std::move(allowed);
                fc.hdeg = profile;
                for (i64 d : ambient) {
                    auto it = std::find(fc.hdeg.begin(), fc.hdeg.end(), d);
                    if (it == fc.hdeg.end()) throw py::ValueError("list.remove(x): x not in list");
                    fc.hdeg.erase(it);
                }
                for (i64 a = 0; a < u; ++a)
                    for (i64 b = a + 1; b < u; ++b)
                        if (adj[a] >> b & 1) fc.u_edges.push_back({a, b});
                i64 zero = 0;
                for (int v = 0; v < u; ++v)
                    if (ext[v] == 0) zero |= 1LL << v;
                i64 best = 0;
                for (i64 s : fc.independent)
                    if ((s & zero) == s) best = std::max<i64>(best, bit_count(s));
                fc.T = 13;
                fc.alphaH = 5 - best;
                fc.eh = 61 - (i64)fc.u_edges.size() - sum(ext);
                for (i64 d : ambient) fc.H_incidence_budgets.push_back(d == 4 ? 2 : 4);
                R.cases.push_back(std::move(fc));
                ++R.counts["cases"];
            };
            if (w289) {
                for (i64 five = -1; five < u; ++five) {
                    std::vector<i64> ambient(u, 4);
                    if (five >= 0) ambient[five] = 5;
                    assignment(ambient);
                }
            } else {
                for (int k = 0; k < 4; ++k)
                    cnfb::combos(0, u, k, [&](const std::vector<int>& fives) {
                        std::vector<i64> ambient(u, 4);
                        for (int v : fives) ambient[v] = 5;
                        assignment(ambient);
                    });
            }
        }
    }
    return R;
}
}  // namespace

Cover13 cover_w288(const Ctx& C, const Lower& lower) { return cover13(C, lower, false); }

Cover13 cover_w289(const Ctx& C, const Lower& lower) {
    Cover13 R = cover13(C, lower, true);
    CK(counts_equal(R.counts, {{"assignments", 854}, {"degree_rejected", 664}, {"union_rejected", 183}, {"cases", 7}}));
    return R;
}

// ---------------------------------------------------------------------------------------
// canonical matrix texts

namespace {
std::string string_text(const std::string& s) {
    js::DumpOptions o;
    o.compact = true;
    return js::dump(js::Value::str(s), o);
}
std::string ints_text(const std::vector<i64>& v) {
    std::string t = "[";
    for (size_t i = 0; i < v.size(); ++i) t += (i ? "," : "") + std::to_string(v[i]);
    return t + "]";
}
std::string rows_text(const std::vector<std::vector<i64>>& A) {
    std::string t = "[";
    for (size_t r = 0; r < A.size(); ++r) t += (r ? "," : "") + ints_text(A[r]);
    return t + "]";
}
std::string labels_text(const std::vector<std::string>& labels) {
    std::string t = "[";
    for (size_t i = 0; i < labels.size(); ++i) t += (i ? "," : "") + string_text(labels[i]);
    return t + "]";
}
std::string triple(i64 a, i64 b, i64 c) { return "[" + std::to_string(a) + "," + std::to_string(b) + "," + std::to_string(c) + "]"; }
}  // namespace

// canonical({'types': types, 'A': A, 'b': b, 'labels': labels}): keys sort as A, b, labels, types
std::string canonical_system(const TypeSystem& S) {
    std::string types = "[";
    for (size_t i = 0; i < S.types.size(); ++i) types += (i ? "," : "") + triple(S.types[i][0], S.types[i][1], S.types[i][2]);
    types += "]";
    return "{\"A\":" + rows_text(S.A) + ",\"b\":" + ints_text(S.b) + ",\"labels\":" + labels_text(S.labels) + ",\"types\":" + types + "}";
}
std::string canonical_scalar_system(const ScalarSystem& S) {
    std::string types = "[";
    for (size_t i = 0; i < S.types.size(); ++i) types += (i ? "," : "") + triple(S.types[i].pat, S.types[i].d, S.types[i].t);
    types += "]";
    return "{\"A\":" + rows_text(S.A) + ",\"b\":" + ints_text(S.b) + ",\"labels\":" + labels_text(S.labels) + ",\"types\":" + types + "}";
}
// canonical(dict(types, pairs, rows, b, labels)): row keys are ints and sort as integers before they become text
std::string canonical_flow_system(const FlowSystem& F) {
    std::string t = "{\"b\":" + ints_text(F.rhs) + ",\"labels\":" + labels_text(F.names) + ",\"pairs\":[";
    for (size_t i = 0; i < F.pairs.size(); ++i) t += std::string(i ? "," : "") + "[" + std::to_string(F.pairs[i].first) + "," + std::to_string(F.pairs[i].second) + "]";
    t += "],\"rows\":[";
    for (size_t r = 0; r < F.rows.size(); ++r) {
        SparseRow row = F.rows[r];
        std::stable_sort(row.begin(), row.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
        t += r ? ",{" : "{";
        for (size_t c = 0; c < row.size(); ++c) t += std::string(c ? "," : "") + "\"" + std::to_string(row[c].first) + "\":" + std::to_string(row[c].second);
        t += "}";
    }
    t += "],\"types\":[";
    for (size_t i = 0; i < F.types.size(); ++i) t += (i ? "," : "") + triple(F.types[i].pat, F.types[i].d, F.types[i].t);
    return t + "]}";
}

// ---------------------------------------------------------------------------------------
// certificate checks

// `len({j for j, y in yy}) == len(yy)` and `all(type(j) is int and 0 <= j < len(b) and type(y) is int and y > 0 ...)`
Dual parse_dual(const js::Value& yy, size_t height) {
    Dual D;
    if (!yy.is_array()) throw py::TypeError("dual is not a list");
    std::set<i64> seen;
    for (const js::Value& e : yy.arr) {
        if (!e.is_array() || e.arr.size() != 2) throw py::ValueError("dual entry is not a pair");
        const js::Value& j = e.arr[0];
        const js::Value& y = e.arr[1];
        py::require(j.is_int() && y.is_int(), "dual entries are integers");
        py::Q jq = py::Q::from_integer_string(j.num), yq = py::Q::from_integer_string(y.num);
        py::require(q_fits_i64(jq) && jq.sign() >= 0 && q_to_i64(jq) < (i64)height && yq.sign() > 0, "dual entry range");
        i64 row = q_to_i64(jq);
        seen.insert(row);
        D.rows.push_back(row);
        if (q_fits_i64(yq) && q_to_i64(yq) < (1LL << 62)) D.w64.push_back(q_to_i64(yq));
        else D.small = false;
        D.weights.push_back(yq);
    }
    py::require(seen.size() == yy.arr.size(), "duplicate dual row");
    return D;
}

namespace {
bool all_nonneg(const std::vector<py::Q>& cols) {
    for (const py::Q& c : cols)
        if (c.sign() < 0) return false;
    return true;
}
}  // namespace

// all(sum(y * A[j][k] for j, y in yy) >= 0 for k in range(width))
bool columns_nonneg_dense(const Dual& D, size_t width, const std::vector<std::vector<i64>>& A) {
    bool fast = D.small && D.rows.size() < 8192;
    if (fast) {
        std::vector<__int128> cols(width, 0);
        for (size_t k = 0; k < D.rows.size() && fast; ++k) {
            const std::vector<i64>& row = A.at(D.rows[k]);
            for (size_t c = 0; c < width; ++c) {
                i64 a = row.at(c);
                if (!a) continue;
                if (a >= (1LL << 40) || a <= -(1LL << 40)) { fast = false; break; }
                cols[c] += (__int128)D.w64[k] * a;
            }
        }
        if (fast) {
            for (const __int128& c : cols)
                if (c < 0) return false;
            return true;
        }
    }
    std::vector<py::Q> cols(width);
    for (size_t k = 0; k < D.rows.size(); ++k) {
        const std::vector<i64>& row = A.at(D.rows[k]);
        for (size_t c = 0; c < width; ++c)
            if (row.at(c) != 0) cols[c] += D.weights[k] * py::Q((long)row[c]);
    }
    return all_nonneg(cols);
}

// for k, a in rows[j].items(): assert 0 <= k < n; columns[k] += w * a; then min(columns) >= 0
bool columns_nonneg_sparse(const Dual& D, size_t width, const std::vector<SparseRow>& rows) {
    std::vector<py::Q> cols(width);
    for (size_t k = 0; k < D.rows.size(); ++k)
        for (const auto& [col, a] : rows.at(D.rows[k])) {
            py::require(col >= 0 && col < (i64)width, "sparse column in range");
            cols[col] += D.weights[k] * py::Q((long)a);
        }
    if (width == 0) throw py::ValueError("min() arg is an empty sequence");
    return all_nonneg(cols);
}

py::Q dual_dot(const Dual& D, const std::vector<i64>& b) {
    py::Q total;
    for (size_t k = 0; k < D.rows.size(); ++k) total += D.weights[k] * py::Q((long)b.at(D.rows[k]));
    return total;
}

bool dot_matches(const py::Q& rhs, const js::Value& stated, bool negative_required) {
    if (!(stated.is_int() || stated.is_float() || stated.is_bool())) return false;
    py::Q s;
    try {
        s = stated.is_int() ? py::Q::from_integer_string(stated.num) : stated.is_bool() ? py::Q(stated.b ? 1 : 0) : py::Q::from_double(stated.f);
    } catch (const py::Exception&) {
        return false;
    }
    return rhs == s && (!negative_required || s.sign() < 0);
}

void check_dense_certificate(const js::Value& e, const std::string& case_hash, const std::string& matrix_hash, size_t ntypes,
                             const std::vector<std::vector<i64>>& A, const std::vector<i64>& b) {
    CK(js::equal(e.at("case_sha256"), jv::s(case_hash)));
    CK(js::equal(e.at("matrix_sha256"), jv::s(matrix_hash)));
    CK(js::equal(e.at("variables"), jv::i((i64)ntypes)) && js::equal(e.at("rows"), jv::i((i64)b.size())));
    Dual D = parse_dual(e.at("dual"), b.size());
    CK(columns_nonneg_dense(D, ntypes, A));
    CK(dot_matches(dual_dot(D, b), e.at("b_dot_dual"), true));
}

}  // namespace s25
}  // namespace d4g
