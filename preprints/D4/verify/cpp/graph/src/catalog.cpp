#include "catalog.hpp"

#include <algorithm>
#include <set>

#include "jx.hpp"
#include "paths.hpp"

namespace d4g {

Catalog load_catalog() {
    const Paths& P = paths();
    Catalog cat;
    cat.text = util::read_file(util::join(P.cont, "alpha4_triangle_free_catalog.json"));
    js::Value data = js::parse(cat.text);
    for (const js::Value& level : data.at("levels").arr) {
        CatalogLevel L;
        for (const js::Value& adj : level.at("graphs").arr) {
            std::vector<unsigned> g;
            for (const js::Value& a : adj.arr) {
                py::require(a.is_int(), "adjacency entries are integers");
                g.push_back((unsigned)a.as_i64());   // range is checked in catalog_verify
            }
            L.graphs.push_back(g);
        }
        for (const js::Value& aug : level.at("augmentations").arr) {
            Augmentation A;
            A.parent = aug.at(0).as_i64();
            A.mask = aug.at(1).as_i64();
            A.child = aug.at(2).as_i64();
            for (const js::Value& m : aug.at(3).arr) A.mapping.push_back(m.as_i64());
            L.augmentations.push_back(A);
        }
        cat.levels.push_back(L);
    }
    return cat;
}

// SHA-256 of alpha4_triangle_free_catalog_verify.py, the Python catalogue verifier that earlier versions of the package shipped.
// Shipped receipts (for example D4/freepart-verified.json) record this digest in source_sha256. The file is gone, so the receipt
// field carries this constant and the step compares its output with the receipt.
static const char* const CATALOG_VERIFIER_SHA256 = "4978396415fb84c67ed95321ca3ae5ffa544b667d4db951b00a71b5d206d24e4";

js::Value catalog_verify(const Catalog& cat) {
    js::Value data = js::parse(cat.text);
    py::require(data.at("alpha_upper").as_i64() == 4 && data.at("max_degree").as_i64() == 5, "catalogue parameters");
    const js::Value& levels = data.at("levels");
    py::require(levels.size() == 14, "14 levels");
    {
        js::Value expect = jv::obj();
        expect.set("n", jv::i(0));
        js::Value gs = jv::arr();
        gs.push(jv::arr());
        expect.set("graphs", gs);
        expect.set("augmentations", jv::arr());
        py::require(js::equal(levels.at(0), expect), "level 0");
    }
    std::vector<i64> counts, augs;
    for (long n = 0; n < (long)levels.size(); ++n) {
        const js::Value& level = levels.at(n);
        py::require(level.at("n").as_i64() == n, "level index");
        const js::Value& graphs = level.at("graphs");
        counts.push_back((i64)graphs.size());
        augs.push_back((i64)level.at("augmentations").size());
        for (const js::Value& adjv : graphs.arr) {
            py::require((long)adjv.size() == n, "adjacency length");
            std::vector<unsigned long long> adj;
            for (const js::Value& a : adjv.arr) {
                py::require(a.is_int() && a.as_i64() >= 0 && a.as_i64() < (1LL << n), "adjacency entry");
                adj.push_back((unsigned long long)a.as_i64());
            }
            for (long u = 0; u < n; ++u) py::require(!(adj[u] >> u & 1), "loop");
            for (long u = 0; u < n; ++u)
                for (long v = u + 1; v < n; ++v) py::require((adj[u] >> v & 1) == (adj[v] >> u & 1), "symmetry");
            for (long u = 0; u < n; ++u)
                for (long v = u + 1; v < n; ++v)
                    if (adj[u] >> v & 1) py::require(!(adj[u] & adj[v]), "triangle");
            int maxdeg = 0;
            for (unsigned long long a : adj) maxdeg = std::max(maxdeg, bit_count(a));
            py::require(maxdeg <= 5, "degree");
            // every 5 vertices contain an edge
            std::vector<int> idx(5);
            if (n >= 5) {
                for (int i = 0; i < 5; ++i) idx[i] = i;
                while (true) {
                    bool edge = false;
                    for (int a = 0; a < 5 && !edge; ++a)
                        for (int b = a + 1; b < 5 && !edge; ++b) edge = adj[idx[a]] >> idx[b] & 1;
                    py::require(edge, "independent 5-set");
                    int i = 4;
                    while (i >= 0 && idx[i] == (int)n - 5 + i) --i;
                    if (i < 0) break;
                    ++idx[i];
                    for (int j = i + 1; j < 5; ++j) idx[j] = idx[j - 1] + 1;
                }
            }
        }
        if (n == 0) continue;
        const js::Value& previous = levels.at(n - 1).at("graphs");
        std::set<std::pair<i64, i64>> covered;
        std::set<i64> children;
        for (const js::Value& aug : level.at("augmentations").arr) {
            py::require(aug.size() == 4, "augmentation record");
            i64 parent = aug.at(0).as_i64(), mask = aug.at(1).as_i64(), child = aug.at(2).as_i64();
            const js::Value& mapping = aug.at(3);
            py::require(0 <= parent && parent < (i64)previous.size() && 0 <= child && child < (i64)graphs.size() &&
                            0 <= mask && mask < (1LL << (n - 1)),
                        "augmentation ranges");
            py::require(covered.insert({parent, mask}).second, "duplicate augmentation");
            children.insert(child);
            std::vector<unsigned long long> old;
            for (const js::Value& a : previous.at(parent).arr) old.push_back((unsigned long long)a.as_i64());
            for (long u = 0; u < n - 1; ++u)
                if (mask >> u & 1) py::require(!(old[u] & (unsigned long long)mask), "mask is independent");
            py::require(bit_count((unsigned long long)mask) <= 5, "mask size");
            for (long u = 0; u < n - 1; ++u)
                if (mask >> u & 1) py::require(bit_count(old[u]) < 5, "degree of attached vertex");
            // every independent 4-set of the parent meets the mask or ... (4-sets with no edge must meet mask)
            for (int a = 0; a < n - 1; ++a)
                for (int b = a + 1; b < n - 1; ++b)
                    for (int c = b + 1; c < n - 1; ++c)
                        for (int d = c + 1; d < n - 1; ++d) {
                            int vs[4] = {a, b, c, d};
                            bool edge = false, hit = false;
                            for (int x = 0; x < 4; ++x) {
                                hit = hit || (mask >> vs[x] & 1);
                                for (int y = x + 1; y < 4; ++y) edge = edge || (old[vs[x]] >> vs[y] & 1);
                            }
                            py::require(edge || hit, "independent 4-set is not hit");
                        }
            std::vector<unsigned long long> raw;
            for (long u = 0; u < n - 1; ++u) raw.push_back(old[u] | ((mask >> u & 1) ? (1ULL << (n - 1)) : 0ULL));
            raw.push_back((unsigned long long)mask);
            std::vector<i64> map;
            for (const js::Value& m : mapping.arr) {
                py::require(m.is_int(), "mapping entries");
                map.push_back(m.as_i64());
            }
            std::vector<i64> sorted_map = map;
            std::sort(sorted_map.begin(), sorted_map.end());
            py::require((long)sorted_map.size() == n, "mapping length");
            for (long i = 0; i < n; ++i) py::require(sorted_map[i] == i, "mapping is a permutation");
            const js::Value& target = graphs.at(child);
            for (long u = 0; u < n; ++u)
                for (long v = u + 1; v < n; ++v) {
                    bool lhs = raw[u] >> v & 1;
                    bool rhs = target.at(map[u]).as_i64() >> map[v] & 1;
                    py::require(lhs == rhs, "isomorphism");
                }
        }
        std::set<std::pair<i64, i64>> expected;
        for (long parent = 0; parent < (long)previous.size(); ++parent) {
            std::vector<unsigned long long> adj;
            for (const js::Value& a : previous.at(parent).arr) adj.push_back((unsigned long long)a.as_i64());
            std::vector<unsigned long long> fours;
            for (int a = 0; a < n - 1; ++a)
                for (int b = a + 1; b < n - 1; ++b)
                    for (int c = b + 1; c < n - 1; ++c)
                        for (int d = c + 1; d < n - 1; ++d) {
                            int vs[4] = {a, b, c, d};
                            bool edge = false;
                            for (int x = 0; x < 4 && !edge; ++x)
                                for (int y = x + 1; y < 4 && !edge; ++y) edge = adj[vs[x]] >> vs[y] & 1;
                            if (!edge) fours.push_back((1ULL << a) | (1ULL << b) | (1ULL << c) | (1ULL << d));
                        }
            for (long mask = 0; mask < (1L << (n - 1)); ++mask) {
                if (bit_count((unsigned long long)mask) > 5) continue;
                bool bad = false;
                for (long u = 0; u < n - 1 && !bad; ++u)
                    if (mask >> u & 1) bad = (adj[u] & (unsigned long long)mask) || bit_count(adj[u]) >= 5;
                if (bad) continue;
                for (unsigned long long s : fours)
                    if (!(((unsigned long long)mask) & s)) { bad = true; break; }
                if (bad) continue;
                expected.insert({parent, mask});
            }
        }
        py::require(covered == expected, "augmentations are exactly the extensions");
        std::set<i64> all_children;
        for (long i = 0; i < (long)graphs.size(); ++i) all_children.insert(i);
        py::require(children == all_children, "every listed graph is a child");
    }
    py::require(counts == std::vector<i64>({1, 1, 2, 3, 7, 13, 32, 71, 179, 290, 313, 105, 12, 1}), "representatives by n");
    py::require(augs == std::vector<i64>({0, 1, 2, 7, 19, 70, 194, 645, 1657, 3225, 3169, 1045, 54, 1}), "augmentations by n");
    py::require(sum(augs) == 10089, "10089 maps");
    js::Value out = jv::obj();
    out.set("status", jv::s("EXACT_COMPLETE_ALPHA4_TRIANGLE_FREE_CATALOG_PASS"));
    out.set("maximum_order", jv::i(13));
    out.set("alpha_upper", jv::i(4));
    out.set("maximum_degree", jv::i(5));
    out.set("representatives_by_n", jv::ints(counts));
    out.set("augmentations_by_n", jv::ints(augs));
    out.set("total_exact_maps", jv::i(10089));
    out.set("catalog_sha256", jv::s(util::sha256_hex(cat.text)));
    out.set("source_sha256", jv::s(CATALOG_VERIFIER_SHA256));
    return out;
}

js::Value FreeCase::to_json() const {
    js::Value c = jv::obj();
    c.set("u", jv::i(u));
    c.set("h", jv::i(h));
    c.set("catalog_graph", jv::i(catalog_graph));
    c.set("ambient", jv::ints(ambient));
    c.set("ext", jv::ints(ext));
    c.set("degrees_U", jv::ints(degrees_U));
    c.set("independent", jv::ints(independent));
    js::Value al = jv::arr();
    for (const auto& [I, ys] : allowed_unions) {
        js::Value pair = jv::arr();
        pair.push(jv::i(I));
        pair.push(jv::ints(ys));
        al.push(pair);
    }
    c.set("allowed_unions", al);
    c.set("hdeg", jv::ints(hdeg));
    js::Value ed = jv::arr();
    for (const auto& [a, b] : u_edges) ed.push(jv::ints({a, b}));
    c.set("u_edges", ed);
    c.set("T", jv::i(T));
    c.set("alphaH", jv::i(alphaH));
    c.set("eh", jv::i(eh));
    c.set("H_incidence_budgets", jv::ints(H_incidence_budgets));
    return c;
}

CoverResult free_part_cover(const Lower& lower, const std::vector<i64>& profile, const Catalog& cat) {
    CoverResult R;
    for (int n = 0; n < 23; ++n)
        for (int a = 1; a <= 5; ++a) R.Q[{n, a}] = q_floor(lower, n, a);
    auto& Q = R.Q;
    i64 fourmax = count_of(profile, 4), fivemax = count_of(profile, 5);
    for (i64 u = 0; u <= std::min<i64>(13, fourmax + fivemax); ++u) {
        i64 h = 22 - u;
        const auto& graphs = cat.levels.at(u).graphs;
        for (i64 gi = 0; gi < (i64)graphs.size(); ++gi) {
            const auto& adj = graphs[gi];
            std::vector<i64> ds;
            for (unsigned a : adj) ds.push_back(bit_count(a));
            std::vector<unsigned> ind;
            for (unsigned s = 1; s < (1u << u); ++s) {
                bool ok = true;
                for (i64 v = 0; v < u && ok; ++v)
                    if (s >> v & 1) ok = !(adj[v] & s);
                if (ok) ind.push_back(s);
            }
            for (i64 k = 0; k <= std::min(u, fivemax); ++k) {
                std::vector<int> comb_idx(k);
                for (int i = 0; i < k; ++i) comb_idx[i] = i;
                bool more = true;
                while (more) {
                    std::vector<i64> ambient(u, 4);
                    for (int v : comb_idx) ambient[v] = 5;
                    if (count_of(ambient, 4) <= fourmax) {
                        ++R.counts["assignments"];
                        std::vector<i64> ext;
                        for (i64 i = 0; i < u; ++i) ext.push_back(ambient[i] - ds[i]);
                        bool bad = false;
                        for (i64 i = 0; i < u; ++i)
                            if (ext[i] < 0 || ext[i] > (ambient[i] == 5 ? 4 : 2)) bad = true;
                        if (bad) {
                            ++R.counts["degree_rejected"];
                        } else {
                            std::vector<std::pair<i64, std::vector<i64>>> allowed;
                            bool rejected = false;
                            for (unsigned I : ind) {
                                std::vector<i64> ks;
                                for (i64 v = 0; v < u; ++v)
                                    if (I >> v & 1) ks.push_back(ext[v]);
                                i64 a = bit_count(I), r = 0, ksum = sum(ks);
                                for (i64 k2 : ks) r += k2 > 0 ? 1 : 0;
                                i64 w = std::min<i64>(3, r);
                                i64 kmax = *std::max_element(ks.begin(), ks.end());
                                std::vector<i64> ys;
                                for (i64 y = kmax; y <= std::min(h, ksum); ++y) {
                                    i64 hit = r == 0 ? 0 : floordiv(y + w - 1, w);
                                    if (hit + Q.at({(int)(h - y), (int)(5 - a)}) <= 13 && (a != 4 || h - y <= 4)) ys.push_back(y);
                                }
                                if (ys.empty()) {
                                    ++R.counts["union_rejected"];
                                    rejected = true;
                                    break;
                                }
                                allowed.push_back({(i64)I, ys});
                            }
                            if (!rejected) {
                                std::vector<i64> hdeg = profile;
                                for (i64 d : ambient) {
                                    auto it = std::find(hdeg.begin(), hdeg.end(), d);
                                    if (it == hdeg.end()) throw py::ValueError("list.remove(x): x not in list");
                                    hdeg.erase(it);
                                }
                                std::vector<std::pair<i64, i64>> edges;
                                for (i64 a = 0; a < u; ++a)
                                    for (i64 b = a + 1; b < u; ++b)
                                        if (adj[a] >> b & 1) edges.push_back({a, b});
                                unsigned zero = 0;
                                for (i64 v = 0; v < u; ++v)
                                    if (ext[v] == 0) zero |= 1u << v;
                                i64 best = 0;   // max(s.bit_count() for s in [0] + ind if s & zero == s)
                                for (unsigned s : ind)
                                    if ((s & zero) == s) best = std::max<i64>(best, bit_count(s));
                                FreeCase fc;
                                fc.u = u;
                                fc.h = h;
                                fc.catalog_graph = gi;
                                fc.ambient = ambient;
                                fc.ext = ext;
                                fc.degrees_U = ds;
                                fc.independent.push_back(0);
                                for (unsigned s : ind) fc.independent.push_back(s);
                                fc.allowed_unions = allowed;
                                fc.hdeg = hdeg;
                                fc.u_edges = edges;
                                fc.T = 13;
                                fc.alphaH = 5 - best;
                                fc.eh = 61 - (i64)edges.size() - sum(ext);
                                for (i64 d : ambient) fc.H_incidence_budgets.push_back(d == 4 ? 2 : 4);
                                R.cases.push_back(fc);
                                ++R.counts["cases"];
                            }
                        }
                    }
                    // next combination
                    int i = k - 1;
                    while (i >= 0 && comb_idx[i] == (int)u - (int)k + i) --i;
                    if (i < 0) {
                        more = false;
                    } else {
                        ++comb_idx[i];
                        for (int j = i + 1; j < k; ++j) comb_idx[j] = comb_idx[j - 1] + 1;
                    }
                }
            }
        }
    }
    return R;
}

}  // namespace d4g
