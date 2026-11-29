// The two graph CNF builders that step 25 (check_d4_census_rule_proofs.py) compares with the shipped formulas:
// t12_C5_family_cnf.build (the five-cycle case of the T12 next frontier) and t13_W288_typed_cnf_v2.build
// (the six graph cases of the W288 three-anchor profile). Both write the text of the producer's CNF.to_file.
#pragma once
#include <vector>

#include "cnfb.hpp"
#include "typesys.hpp"

namespace d4g {

struct BuiltCnf {
    cnfb::Cnf cnf;
    std::vector<i64> degree;
    std::vector<Type3> types;   // build_w288_cnf only
};

// t12_C5_family_cnf.build(hdeg): hdeg is the sorted descending degree list of the 17 vertices outside the five-cycle.
BuiltCnf build_c5_cnf(const std::vector<i64>& hdeg);

// t13_W288_typed_cnf_v2.build(z, table, Q), z one case of the W288 three-anchor cover.
BuiltCnf build_w288_cnf(const FreeCase& z, const Lower& lower, const FloorMap& Q);

}  // namespace d4g
