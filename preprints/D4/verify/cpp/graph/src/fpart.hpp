// freepart.py, seed11.py, shape_caps.py, k2_analytic.py: the free-part covers and the small
// integer arguments of the W280 to W286 profiles.
#pragma once
#include <map>
#include <string>
#include <vector>

#include "catalog.hpp"
#include "json.hpp"
#include "tables.hpp"

namespace d4g {

using Floors = std::map<std::pair<int, int>, i64>;   // freepart.floors_by_order

// seed11.propagate(): (the tenth table as HullTable, the eleventh as Induction)
struct Propagated {
    HullTable base;
    Induction table;
};
Propagated propagate();
extern const std::map<std::pair<int, int>, i64> SEEDS10;

// freepart.py
js::Value cover_rows(const std::vector<js::Value>& profiles, const Lower& lower, const Catalog& cat);
js::Value empty_free_part(const std::vector<i64>& degrees, const Floors& order_floors);
js::Value saturated_eight(i64 edges, const std::vector<i64>& degrees, const std::vector<i64>& ambient, const std::vector<i64>& external,
                          const std::vector<unsigned>& adjacency, const std::map<i64, i64>& caps);   // null when not excluded

// k2_analytic.py
bool k2_covers(const js::Value& case_json);
bool k2_covers(const FreeCase& c);
js::Value check_profile(const std::vector<i64>& degrees, i64 edge_floor20, const Floors& floors);

// shape_caps.py
struct StarShape {
    bool found = false;
    i64 leaves = 0, degree = 0;
};
StarShape star_shape(const FreeCase& c);
StarShape star_shape(const js::Value& case_json);
i64 neighborhood_floor(i64 bearing_degree, i64 large_count, i64 threshold);
i64 neighborhood_capacity(i64 bearing_degree, i64 triangle_budget, i64 threshold);
i64 control_capacities();
js::Value star_numeric_proof(i64 leaves, i64 center_degree, const Floors& minima);

}  // namespace d4g
