// The lowest layer of the graph-anchor stage (unit U5, started): the exact functions that the price_* modules share.
//   low_paths.py (path_costs, combined, signatures, feasible), rank_incidence.py (edge_bound, checked_bound),
//   rank_joint.py (independence_wedges, degree_profile), price_profiles.py (degree_witness, check_witness, leaf_choices).
// Python names are in the comments of each definition. Not wired into a stage yet.
#pragma once
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <vector>

#include "layers.hpp"
#include "sign_graph.hpp"

namespace d4s::price {

using Costs = std::vector<long>;
using Signature = std::tuple<long, long, Costs>;   // (edges, triangles, costs)

// low_paths.py
Costs path_costs(const std::vector<long>& stubs, bool cycle);
Costs combined(const Costs& left, const Costs& right);
const std::vector<Signature>& signatures(long zero, long one, long two, long alpha);
// floors: {size: edge floor}
bool feasible(const sign::TriangleTable& table, const std::map<long, long>& floors, long size, long alpha, long edges, long triangles, long zeros, long ones,
              long twos);

// rank_incidence.edge_bound(population, dimension, upper, negative_cut=None, envelope=False): the dictionary (Fractions as strings)
struct EdgeBound {
    js::Value json;
    long dimension = 0, population = 0, edge_floor = 0;
    Q cosine_upper, negative_projection_cut;
};
EdgeBound edge_bound(long population, long dimension, const Q& upper, const Q* negative_cut, bool envelope);
// rank_incidence.checked_bound(prepared, matching, envelope=True)
EdgeBound checked_bound(Prepared& prepared, bool matching, bool envelope);

// rank_joint.independence_wedges(size, edges, max_degree)
long independence_wedges(long size, long edges, long max_degree);
// rank_joint.degree_profile(bound, independence): (floors by size, {edges: (max_degree, wedge_upper)})
struct DegreeProfile {
    std::map<long, long> floors;
    std::map<long, std::pair<long, long>> by_edges;
};
DegreeProfile degree_profile(const EdgeBound& bound, bool independence);

// price_profiles.py
using Limits = std::pair<std::map<long, std::vector<long>>, std::vector<long>>;   // (allowed: degree -> costs, budgets)
using LowDegrees = std::function<bool(long zeros, long ones, long twos)>;
// returns the sorted degree list, or nullopt after exact coverage; `visit` is called once per search node
std::optional<std::vector<long>> degree_witness(const std::vector<long>& prefix, long maximum, long edges, long wedges, long independence,
                                                const std::function<void()>& visit, const Limits* vertex_limits, const LowDegrees* low_degrees);
void check_witness(const std::vector<long>& degrees, const std::vector<long>& prefix, long edges, long wedges, long maximum, const Limits* limits);
std::vector<long> leaf_choices(const sign::TriangleTable& table, long size, long independence, long edges, long triangles, long zeros, long leaves,
                               const std::pair<long, long>* profile);

}  // namespace d4s::price
