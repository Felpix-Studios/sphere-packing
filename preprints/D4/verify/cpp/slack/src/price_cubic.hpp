// cubic-5824/cubic_masks.py, test_incumbent.py and price_cubic.py (unit U5, started). Not wired into a stage yet.
#pragma once
#include <optional>
#include <string>
#include <tuple>
#include <vector>

#include "layers.hpp"
#include "price_base.hpp"

namespace d4s::price {

// cubic_masks.signatures(zeros, ones, twos, threes, alpha): nullopt for Python None
struct CubicSignatures {
    std::vector<Signature> items;   // sorted (edges, triangles, costs)
    long covered = 0;
};
std::optional<CubicSignatures> cubic_signatures(long zeros, long ones, long twos, long threes, long alpha);
struct OrbitInfo {
    long representatives = 0, legal = 0, invalid = 0;
};
OrbitInfo orbit_counts(long size);   // cubic_masks.orbits(size): number of representatives and the mask partition

// price_cubic.run(output, replay): writes output/result.json and returns the report (without "status")
js::Value cubic_run(const std::string& output, bool replay, std::string* line);

}  // namespace d4s::price
