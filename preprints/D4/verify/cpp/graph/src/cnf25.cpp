#include "cnf25.hpp"

#include <map>
#include <set>
#include <string>

namespace d4g {

using namespace cnfb;

namespace {

using Pair = std::pair<int, int>;

std::string key2(const char* kind, int a, int b) { return std::string(kind) + "|" + std::to_string(a) + "|" + std::to_string(b); }
std::string key1(const char* kind, int a) { return std::string(kind) + "|" + std::to_string(a); }

// The pair map of the builders: `fixed` (0 or 1) and `var` (variable number), both in insertion order, which is the
// lexicographic order of combinations(range(n), 2) for `var`.
struct Edges {
    std::map<Pair, int> fixed, var;
    Lit edge(int a, int c) const {
        Pair e = a < c ? Pair{a, c} : Pair{c, a};
        auto f = fixed.find(e);
        if (f != fixed.end()) return f->second ? LT : LF;
        return LV(var.at(e));
    }
};

void six_vertex_clauses(Cnf& cnf, const Edges& edges, int n) {
    std::vector<Lit> table(n * n, LF);
    for (int first = 0; first < n; ++first)
        for (int second = first + 1; second < n; ++second)
            table[first * n + second] = edges.edge(first, second);
    combos(0, n, 6, [&](const std::vector<int>& vertices) {
        std::array<int, 15> literals;
        size_t count = 0;
        for (size_t first = 0; first < vertices.size(); ++first) {
            const Lit* row = &table[vertices[first] * n];
            for (size_t second = first + 1; second < vertices.size(); ++second) {
                Lit edge = row[vertices[second]];
                if (edge.kind == 1) return;
                if (edge.kind == 2) literals[count++] = edge.v;
            }
        }
        cnf.append(std::vector<int>(literals.begin(), literals.begin() + count));
    });
}

// b.cardinality(cnf, pool, [x for e, x in var.items() if v in e], d - const, d - const, ('degree', v)) for every vertex
void degree_constraints(Cnf& cnf, Pool& pool, const Edges& E, const std::vector<i64>& degree) {
    for (int v = 0; v < (int)degree.size(); ++v) {
        std::vector<int> ls;
        i64 constant = 0;
        for (const auto& [e, x] : E.var)
            if (e.first == v || e.second == v) ls.push_back(x);
        for (const auto& [e, x] : E.fixed)
            if (e.first == v || e.second == v) constant += x;
        cardinality(cnf, pool, ls, degree[v] - constant, degree[v] - constant, key1("degree", v));
    }
}

}  // namespace

BuiltCnf build_c5_cnf(const std::vector<i64>& hdeg) {
    bool sorted_desc = true;
    for (size_t i = 1; i < hdeg.size(); ++i) sorted_desc = sorted_desc && hdeg[i - 1] >= hdeg[i];
    py::require(hdeg.size() == 17 && sum(hdeg) == 97 && sorted_desc && *std::min_element(hdeg.begin(), hdeg.end()) >= 4 &&
                    *std::max_element(hdeg.begin(), hdeg.end()) <= 7,
                "t12_C5_family_cnf.build: degree list");
    const int u = 5, n = 22;
    BuiltCnf R;
    R.degree.assign(5, 5);
    R.degree.insert(R.degree.end(), hdeg.begin(), hdeg.end());
    const std::vector<i64>& degree = R.degree;
    const std::set<Pair> free_edges = {{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}};
    Pool pool;
    Cnf& cnf = R.cnf;
    Edges E;
    for (int a = 0; a < u; ++a)
        for (int c = a + 1; c < u; ++c) E.fixed[{a, c}] = free_edges.count({a, c}) ? 1 : 0;
    for (int a = u; a < n; ++a)
        for (int c = a + 1; c < n; ++c)
            if (degree[a] + degree[c] > 13) E.fixed[{a, c}] = 1;
    for (int a = 0; a < n; ++a)
        for (int c = a + 1; c < n; ++c)
            if (!E.fixed.count({a, c})) E.var[{a, c}] = pool.id(key2("edge", a, c));
    degree_constraints(cnf, pool, E, degree);
    combos(0, n, 3, [&](const std::vector<int>& vs) {
        if (vs[0] < u || vs[1] < u || vs[2] < u) {
            clause(cnf, {neg(E.edge(vs[0], vs[1])), neg(E.edge(vs[0], vs[2])), neg(E.edge(vs[1], vs[2]))});
        }
    });
    std::vector<int> triangles;
    std::map<int, std::vector<int>> incident;
    for (int v = u; v < n; ++v) incident[v] = {};
    combos(u, n, 3, [&](const std::vector<int>& vs) {
        Lit es[3] = {E.edge(vs[0], vs[1]), E.edge(vs[0], vs[2]), E.edge(vs[1], vs[2])};
        std::vector<Lit> unknown;
        for (const Lit& x : es) {
            py::require(x.kind != 0, "t12_C5_family_cnf.build: a fixed absent edge among the outside vertices");
            if (x.kind != 1) unknown.push_back(x);
        }
        int t = pool.id("triangle|" + std::to_string(vs[0]) + "|" + std::to_string(vs[1]) + "|" + std::to_string(vs[2]));
        triangles.push_back(t);
        for (const Lit& x : unknown) clause(cnf, {LV(-t), x});
        std::vector<Lit> row = {LV(t)};
        for (const Lit& x : unknown) row.push_back(neg(x));
        clause(cnf, row);
        for (int v : vs) incident[v].push_back(t);
    });
    cardinality(cnf, pool, triangles, 12, 12, "triangles");
    for (auto& [v, ts] : incident) {
        i64 d = degree[v];
        i64 low = std::max<i64>(1, d - 5), high;
        if (d == 4) high = 1;
        else if (d == 5) high = 3;
        else if (d == 6) high = 4;
        else if (d == 7) high = 3;
        else throw py::KeyError(std::to_string(d));
        cardinality(cnf, pool, ts, low, high, key1("incidence", v));
        int state2 = pool.id("counter|incidence|" + std::to_string(v) + "|" + std::to_string(ts.size()) + "|2");
        for (int a = 0; a < u; ++a) clause(cnf, {neg(E.edge(a, v)), LV(-state2)});
        if (d == 4) {
            std::vector<int> free_neighbors;
            for (int a = 0; a < u; ++a) {
                Lit x = E.edge(a, v);
                py::require(x.kind == 2, "t12_C5_family_cnf.build: attachment edges are variables");
                free_neighbors.push_back(x.v);
            }
            cardinality(cnf, pool, free_neighbors, 2, 2, key1("free_neighbors", v));
        }
    }
    six_vertex_clauses(cnf, E, n);
    // Equal-degree outside vertices are relabelled in nondecreasing order of their attachment mask.
    for (int a = u; a < n - 1; ++a) {
        int c = a + 1;
        if (degree[a] != degree[c]) continue;
        for (int pa = 0; pa < (1 << u); ++pa)
            for (int pc = 0; pc < pa; ++pc) {
                std::vector<Lit> row;
                for (int v = 0; v < u; ++v) {
                    row.push_back((pa >> v & 1) ? neg(E.edge(v, a)) : E.edge(v, a));
                    row.push_back((pc >> v & 1) ? neg(E.edge(v, c)) : E.edge(v, c));
                }
                clause(cnf, row);
            }
    }
    return R;
}

BuiltCnf build_w288_cnf(const FreeCase& z, const Lower& lower, const FloorMap& Q) {
    py::require(z.T == 13 && 1 <= z.u && z.u <= 8, "t13_W288_typed_cnf_v2.build: case");
    BuiltCnf R;
    R.degree = z.ambient;
    R.degree.insert(R.degree.end(), z.hdeg.begin(), z.hdeg.end());
    const std::vector<i64>& degree = R.degree;
    {
        std::vector<i64> want;
        for (int i = 0; i < 3; ++i) want.push_back(7);
        for (int i = 0; i < 11; ++i) want.push_back(6);
        for (int i = 0; i < 3; ++i) want.push_back(5);
        for (int i = 0; i < 5; ++i) want.push_back(4);
        py::require(sorted_desc(degree) == want, "t13_W288_typed_cnf_v2.build: degree profile");
    }
    ScalarSystem S = neighbor_constraints(z, lower, Q);
    const std::vector<Type3>& types = S.types;
    R.types = types;
    const int u = (int)z.u, n = 22;
    Pool pool;
    Cnf& cnf = R.cnf;
    Edges E;
    std::set<Pair> free_edges;
    for (const auto& [a, b] : z.u_edges) free_edges.insert({(int)a, (int)b});
    for (int a = 0; a < u; ++a)
        for (int c = a + 1; c < u; ++c) E.fixed[{a, c}] = free_edges.count({a, c}) ? 1 : 0;
    for (int a = u; a < n; ++a)
        for (int c = a + 1; c < n; ++c)
            if (degree[a] + degree[c] > 13) E.fixed[{a, c}] = 1;
    for (int a = 0; a < n; ++a)
        for (int c = a + 1; c < n; ++c)
            if (!E.fixed.count({a, c})) E.var[{a, c}] = pool.id(key2("edge", a, c));
    degree_constraints(cnf, pool, E, degree);
    combos(0, n, 3, [&](const std::vector<int>& vs) {
        if (vs[0] < u || vs[1] < u || vs[2] < u) {
            clause(cnf, {neg(E.edge(vs[0], vs[1])), neg(E.edge(vs[0], vs[2])), neg(E.edge(vs[1], vs[2]))});
        }
    });
    std::vector<int> triangles;
    std::map<int, std::vector<int>> incident;
    for (int v = u; v < n; ++v) incident[v] = {};
    std::vector<std::array<int, 3>> constants;
    combos(u, n, 3, [&](const std::vector<int>& vs) {
        Lit es[3] = {E.edge(vs[0], vs[1]), E.edge(vs[0], vs[2]), E.edge(vs[1], vs[2])};
        bool absent = false;
        std::vector<Lit> unknown;
        for (const Lit& x : es) {
            if (x.kind == 0) absent = true;
            if (x.kind != 1) unknown.push_back(x);
        }
        if (absent) return;
        if (unknown.empty()) {
            constants.push_back({vs[0], vs[1], vs[2]});
            return;
        }
        int t = pool.id("triangle|" + std::to_string(vs[0]) + "|" + std::to_string(vs[1]) + "|" + std::to_string(vs[2]));
        triangles.push_back(t);
        for (const Lit& x : unknown) clause(cnf, {LV(-t), x});
        std::vector<Lit> row = {LV(t)};
        for (const Lit& x : unknown) row.push_back(neg(x));
        clause(cnf, row);
        for (int v : vs) incident[v].push_back(t);
    });
    py::require(constants.size() == 1, "t13_W288_typed_cnf_v2.build: one constant triangle");
    cardinality(cnf, pool, triangles, 13 - (i64)constants.size(), 13 - (i64)constants.size(), "triangles");
    std::map<int, i64> constant_inc;
    for (int v = u; v < n; ++v) {
        i64 c = 0;
        for (const auto& vs : constants)
            if (vs[0] == v || vs[1] == v || vs[2] == v) ++c;
        constant_inc[v] = c;
    }
    auto high_of = [&](i64 d) -> i64 {
        if (d == 4) return 2;
        if (d == 5) return 4;
        if (d == 6) return 5;
        if (d == 7) return 4;
        throw py::KeyError(std::to_string(d));
    };
    for (auto& [v, ts] : incident) {
        i64 d = degree[v], c = constant_inc[v];
        i64 low = std::max<i64>(1, d - 5), high = high_of(d);
        cardinality(cnf, pool, ts, low - c, high - c, key1("incidence", v));
    }
    auto state = [&](int v, i64 k) -> Lit {
        i64 j = k - constant_inc[v];
        if (j <= 0) return LT;
        if (j > std::min<i64>((i64)incident[v].size(), high_of(degree[v]) - constant_inc[v] + 1)) return LF;
        return LV(pool.id("counter|incidence|" + std::to_string(v) + "|" + std::to_string(incident[v].size()) + "|" + std::to_string(j)));
    };
    std::map<int, std::vector<std::pair<int, int>>> vtypes;   // v -> [(type index, variable)]
    for (int v = u; v < n; ++v) {
        std::vector<std::pair<int, int>> dd;
        for (int i = 0; i < (int)types.size(); ++i) {
            const Type3& ty = types[i];
            if (ty.d != degree[v]) continue;
            int x = pool.id("type|" + std::to_string(v) + "|" + std::to_string(i));
            dd.push_back({i, x});
            for (int a = 0; a < u; ++a) {
                Lit e = E.edge(a, v);
                clause(cnf, {LV(-x), (ty.pat >> a & 1) ? e : neg(e)});
            }
            clause(cnf, {LV(-x), state(v, ty.t)});
            clause(cnf, {LV(-x), neg(state(v, ty.t + 1))});
        }
        std::vector<Lit> row;
        for (const auto& [i, x] : dd) row.push_back(LV(x));
        clause(cnf, row);
        vtypes[v] = dd;
    }
    for (int a = u; a < n; ++a)
        for (int c = a + 1; c < n; ++c)
            for (const auto& [i, x] : vtypes[a])
                for (const auto& [j, y] : vtypes[c])
                    if (!type_compatible(types[i], types[j], Q, 13, false)) clause(cnf, {neg(E.edge(a, c)), LV(-x), LV(-y)});
    for (int a = 0; a < u; ++a) {
        std::vector<int> weighted;
        for (int v = u; v < n; ++v)
            for (i64 k = 1; k <= high_of(degree[v]); ++k) {
                int y = pool.id("free_weight|" + std::to_string(a) + "|" + std::to_string(v) + "|" + std::to_string(k));
                weighted.push_back(y);
                Lit e = E.edge(a, v), ss = state(v, k);
                clause(cnf, {LV(-y), e});
                clause(cnf, {LV(-y), ss});
                clause(cnf, {LV(y), neg(e), neg(ss)});
            }
        cardinality(cnf, pool, weighted, 0, z.H_incidence_budgets.at(a), key1("free_weight_sum", a));
    }
    six_vertex_clauses(cnf, E, n);
    for (int a = u; a < n - 1; ++a) {
        int c = a + 1;
        if (degree[a] != degree[c]) continue;
        for (const auto& [i, x] : vtypes[a])
            for (const auto& [j, y] : vtypes[c])
                if (i > j) clause(cnf, {LV(-x), LV(-y)});
    }
    return R;
}

}  // namespace d4g
