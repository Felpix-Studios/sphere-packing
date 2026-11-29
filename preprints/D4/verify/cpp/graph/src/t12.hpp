// t12_duals.py (verify mode), catalog_type_constraints_v2.py and t12_complete_freepart_constraints.py:
// the necessary type systems of the W280/W281 free parts and their integer Farkas certificates.
#pragma once
#include <string>
#include <vector>

#include "fpart.hpp"
#include "json.hpp"
#include "tables.hpp"

namespace d4g {

// The case dictionary of t12_duals.enrich (keys u, h, ambient, ext, hdeg, independent, alphaH, T, u_edges, eh, H_incidence_budgets).
struct TypeCase {
    i64 u = 0, h = 0, alphaH = 0, T = 0, eh = 0;
    std::vector<i64> ambient, ext, hdeg, independent, H_incidence_budgets;
    std::vector<std::pair<i64, i64>> u_edges;
};

struct TypeSystem {
    std::vector<std::array<i64, 3>> types;       // (pattern, degree, triangles)
    std::vector<std::vector<i64>> A;
    std::vector<i64> b;
    std::vector<std::string> labels;
};

using FloorMap = std::map<std::pair<int, int>, i64>;

// catalog_type_constraints_v2.constraints(z, table, Q)
TypeSystem base_constraints(const TypeCase& z, const Lower& lower, const FloorMap& Q);
// t12_complete_freepart_constraints.constraints(z, table, Q)
TypeSystem t12_constraints(const TypeCase& z, const Lower& lower, const FloorMap& Q);

// t12_duals.certify(matrix, rhs, width, multipliers) with Python's type checks on a decoded JSON value.
bool certify(const std::vector<std::vector<i64>>& matrix, const std::vector<i64>& rhs, size_t width, const js::Value& multipliers);
// t12_duals.fingerprint(types, matrix, rhs): sha256 of the compact JSON
std::string fingerprint(const std::vector<std::array<i64, 3>>& types, const std::vector<std::vector<i64>>& matrix, const std::vector<i64>& rhs);
// t12_duals.regression(): the eight malformed-certificate controls
void regression();
// t12_duals.enrich(profile, part, levels)
TypeCase enrich(const js::Value& profile, const js::Value& part, const Catalog& cat);
bool is_five_cycle(const TypeCase& c);

}  // namespace d4g
