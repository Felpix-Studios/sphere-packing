// sign_graph.py and near_turan.py of the producer tree (exact lower bounds of the graph tally).
#pragma once
#include <array>
#include <map>
#include <optional>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "json.hpp"
#include "rational.hpp"

namespace d4s::sign {

using py::Q;
using Row = std::array<long, 4>;   // (edges, wedges, triangles, marks)
constexpr long POPULATION = 22;
constexpr Row TARGET = {43, 127, 6, 739};

long balanced(long size, long parts, long degree);
long ceildiv(long numerator, long denominator);
std::vector<long> triangle_free_caps(long max_alpha);
std::optional<long> two_point_min(const std::vector<std::pair<long, long>>& values, long width, long total);
js::Value target_obstruction(const Row& row = TARGET);

class TriangleTable {
public:
    explicit TriangleTable(long size = POPULATION, long max_alpha = 5);
    long lower(long count, long alpha, long edges) const;
    std::optional<long> lower_get(long count, long alpha, long edges) const;   // table.lower.get((count, alpha, edges))
    std::optional<long> needed_edges(long count, long alpha, long triangles) const;
    std::vector<std::array<long, 3>> options(long count, long alpha, long edges, long triangles) const;
    bool accept_triangles(long count, long alpha, long edges, long triangles) const;
    long max_wedges(long edges, long triangles, std::optional<long> max_degree = std::nullopt) const;
    std::optional<long> triangle_floor(long edges, long wedges, long prior, std::optional<long> max_degree = std::nullopt) const;
    js::Value dump() const;   // the whole table, for tests
    long size;
    std::vector<long> caps;

private:
    std::map<std::tuple<long, long, long>, long> lower_;
    std::map<std::pair<long, long>, std::vector<std::optional<long>>> edge_min_;
    mutable std::map<std::tuple<long, long, long, bool>, long> memo_;
};

Row graph_counts(const std::vector<std::pair<long, long>>& edges, long size = POPULATION);
std::pair<std::vector<long>, Row> clique_witness();

struct Tally {
    js::Value json;           // the dictionary exact_tally returns, Fractions as strings
    Q credit, incumbent_credit;
    Row row, incumbent_row;
};
// cover: the result of cover_certificate() or null; profile: {edges: (cap, wedges)} or null
Tally exact_tally(const Q& mark_one, const Q& mark_mixed, const Q& extra_two, const Q& extra_three, const TriangleTable& table, const js::Value* cover,
                  long edge_floor = 38, const std::map<long, std::pair<long, long>>* profile = nullptr);

std::vector<std::vector<long>> partitions(long total, long parts, long least = 1);
js::Value cover_certificate();

}  // namespace d4s::sign
