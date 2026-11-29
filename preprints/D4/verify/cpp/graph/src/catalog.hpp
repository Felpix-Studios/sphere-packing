// The triangle-free alpha <= 4 catalogue (alpha4_triangle_free_catalog.json): its exact replay
// (alpha4_triangle_free_catalog_verify.py) and the free-part covers built on it
// (t13_W287_freepart_cover.py).
#pragma once
#include <string>
#include <vector>

#include "json.hpp"
#include "pyint.hpp"
#include "tables.hpp"

namespace d4g {

struct Augmentation {
    i64 parent, mask, child;
    std::vector<i64> mapping;
};
struct CatalogLevel {
    std::vector<std::vector<unsigned>> graphs;   // adjacency bit masks
    std::vector<Augmentation> augmentations;
};
struct Catalog {
    std::vector<CatalogLevel> levels;
    std::string text;                            // file bytes (for the digest)
};

Catalog load_catalog();                          // reads alpha4_triangle_free_catalog.json
js::Value catalog_verify(const Catalog& cat);    // alpha4_triangle_free_catalog_verify.verify(): the receipt

// One free-part case (the dict that t13_W287_freepart_cover.cover appends).
struct FreeCase {
    i64 u, h, catalog_graph;
    std::vector<i64> ambient, ext, degrees_U;
    std::vector<i64> independent;                 // [0] + ind
    std::vector<std::pair<i64, std::vector<i64>>> allowed_unions;
    std::vector<i64> hdeg;
    std::vector<std::pair<i64, i64>> u_edges;
    i64 T = 13, alphaH, eh;
    std::vector<i64> H_incidence_budgets;
    js::Value to_json() const;
};

struct CoverResult {
    std::vector<FreeCase> cases;
    OrderedCounter counts;
    std::map<std::pair<int, int>, i64> Q;
};
// t13_W287_freepart_cover.cover(table, profile)
CoverResult free_part_cover(const Lower& lower, const std::vector<i64>& profile, const Catalog& cat);

}  // namespace d4g
