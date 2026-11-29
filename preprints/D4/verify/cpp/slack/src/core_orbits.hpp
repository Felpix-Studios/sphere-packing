// monitor/core_orbits.py (producer tree): bounded-degree undirected cores deduplicated by relabeling.
// The Python canonical form is pynauty.canon_label. This port uses its own canonical form (refinement of the vertex colors,
// then the lexicographically least adjacency word over the orderings that respect the refined cells). Two graphs get the same
// key exactly when they are isomorphic, as with pynauty; the key rows are not the same tuples. The consumers (price_nine,
// price_tags) use only the number of classes and loops over every class, and the outputs they build are invariant under the
// choice of the representative.
#pragma once
#include <vector>

namespace d4s::price {

using Rows = std::vector<unsigned long>;   // adjacency rows as bit masks, bit j of row i set when i and j are adjacent

// relabel(rows, order): new vertex i is old vertex order[i]; ValueError unless `order` is a permutation
Rows relabel(const Rows& rows, const std::vector<int>& order);
// graph_key(rows): canonical form of an undirected graph with at most 9 vertices (rows must be symmetric without loops)
Rows graph_key(const Rows& rows);
// core_graphs(size, degree=3): the sorted classes of graphs on `size` vertices with maximum degree at most `degree`
// (size 0 to 8, degree 0 to 3; ValueError otherwise)
const std::vector<Rows>& core_graphs(long size, long degree = 3);

}  // namespace d4s::price
