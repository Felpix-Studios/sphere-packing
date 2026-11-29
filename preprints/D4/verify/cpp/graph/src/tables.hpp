// Triangle-count tables of the graph steps: census.Triangles (hull minimum), the seeded
// modules seeded_triangle_table*.py (the same code with seed lines), and the independent
// two-support induction (independent_triangles.py, independent_seeded_triangles.py).
#pragma once
#include <array>
#include <map>
#include <string>
#include <utility>
#include <vector>

#include "pyint.hpp"

namespace d4g {

constexpr int SIZE = 23;           // census.SIZE
constexpr i64 INF = 1000000000000LL;  // independent_triangles.INF

// (size, alpha) -> minimum edge count that allows t triangles, one entry per t.
using EdgeRows = std::map<std::pair<int, int>, std::vector<i64>>;
using Lower = std::map<std::array<int, 3>, i64>;   // (size, alpha, edges) -> triangle lower bound

struct Option {
    i64 removed, minimum, through;
};
using Options = std::vector<std::pair<i64, Option>>;   // dict in insertion order: degree ascending

struct Seed {
    int size, alpha;
    i64 value;
};

i64 balanced(i64 count, i64 parts, i64 order);                       // census.balanced
i64 mincost(const std::vector<std::pair<i64, i64>>& options, i64 width, i64 total);   // census.mincost
i64 minsum_two_support(std::vector<std::pair<i64, i64>> options, i64 n, i64 total);   // independent_triangles
std::vector<i64> hereditary();                                       // census.hereditary(), SIZE + 1 entries

// census.Triangles and the seeded subclasses: `seeds` are the `if size==s and alpha==a:left=max(left,v)` lines.
struct HullTable {
    Lower lower;
    EdgeRows edge;
    explicit HullTable(const std::vector<Seed>& seeds = {});
    Options options(int size, int alpha, i64 edges, i64 triangles) const;
};

// independent_triangles.Induction / independent_seeded_triangles.SeededInduction.
struct Induction {
    Lower lower;
    EdgeRows min_edge;
    std::vector<i64> caps;
    Induction(int nmax, int amax, const std::map<std::pair<int, int>, i64>& seeds = {});
    Options options(int n, int a, i64 e, i64 t) const;
};

// The named tables: "unseeded", "v2" .. "v10", "q13_sixteen" (all HullTable with the module's seed lines).
std::vector<Seed> seeds_of(const std::string& name);
HullTable make_table(const std::string& name);

// seeded_triangle_table.digest(table)
std::string digest(const Lower& lower);
// freepart.floors_by_order(table): minimum over edges per (order, alpha), insertion order = key order.
std::map<std::pair<int, int>, i64> floors_by_order(const Lower& lower);
// min(v for (m,b,e),v in lower.items() if (m,b)==(n,a)); KeyError-free: throws ValueError when empty.
i64 q_floor(const Lower& lower, int n, int a);
// lower.get((n,a,e)); returns false when absent
bool lower_get(const Lower& lower, int n, int a, i64 e, i64& out);

}  // namespace d4g
