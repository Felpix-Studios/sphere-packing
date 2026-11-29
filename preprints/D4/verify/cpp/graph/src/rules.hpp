// The census rules of graph22_v32_census.py: the exclusion predicates of the 49 rules (the
// producer's `exclusion(edges, degrees, T)` functions and rule classes), the graph_frontier
// bounds and class_rules.triangle_bound. Predicates take the degree sequence in the order the
// transcript gives it (non-increasing) and return true when the profile is excluded.
#pragma once
#include <map>
#include <set>
#include <string>
#include <vector>

#include "tables.hpp"

namespace d4g {

using Degrees = std::vector<i64>;

// ---- graph_frontier.py and class_rules.py ----
bool anchor_clique_contradiction(i64 edges, const Degrees& degrees, const std::vector<i64>& floors);
i64 triangle_bound(i64 edges, const Degrees& degrees, i64 pair_floor, i64 triple_floor);
i64 induced_triangle_bound(const HullTable& table, i64 edges, const Degrees& degrees, const std::vector<i64>& floors);
i64 deletion_amplified_bound(const HullTable& table, i64 edges, const Degrees& degrees, const std::vector<i64>& floors,
                             int alpha_global = 5);
bool equality_clique_contradiction(const HullTable& table, i64 edges, const Degrees& degrees, i64 triangles,
                                   const std::vector<i64>& floors, int alpha_global = 5);

// ---- rule classes ----
struct StructuralRules {            // structural_rules_v2.Rules
    const HullTable& table;
    const std::vector<i64>& floors;
    std::map<std::pair<int, int>, i64> q;
    StructuralRules(const HullTable& table, const std::vector<i64>& floors);
    bool isolated(i64 edges, const Degrees& d, i64 T) const;
    bool clique_bearing(i64 edges, const Degrees& d, i64 T) const;
    bool k4_nine(i64 edges, const Degrees& d, i64 T) const;
    bool exclusion(i64 edges, const Degrees& d, i64 T) const;
};

struct IsolatedCapacityRule {       // isolated_capacity_rule.Rule
    const HullTable& table;
    const std::vector<i64>& floors;
    std::map<std::pair<int, int>, i64> q;
    mutable std::map<std::vector<i64>, std::pair<bool, std::string>> cache;
    IsolatedCapacityRule(const HullTable& table, const std::vector<i64>& floors);
    bool exclusion(i64 edges, const Degrees& d, i64 T) const;
    std::pair<bool, std::string> run(i64 edges, const Degrees& d, i64 T) const;   // (verdict, reason)
};

struct CliqueAttachmentRule {       // clique_attachment_rule.Rule
    const HullTable& table;
    const std::vector<i64>& floors;
    std::vector<i64> q;
    CliqueAttachmentRule(const HullTable& table, const std::vector<i64>& floors);
    bool exclusion(i64 edges, const Degrees& d, i64 T) const;
};

// ---- the module-level `exclusion` functions, by module name ----
bool universal11(i64 e, const Degrees& d, i64 T);     // q22_eleven_triangles_rule
bool universal10(i64 e, const Degrees& d, i64 T);     // q22_ten_triangles_rule
bool no62t11(i64 e, const Degrees& d, i64 T);         // e62_t11_freepart_rule
bool w293t14(i64 e, const Degrees& d, i64 T);         // t14_W293_freepart_rule
bool w282t12(i64 e, const Degrees& d, i64 T);         // t12_W282_seed8_rule
bool e62t12eight(i64 e, const Degrees& d, i64 T);     // e62_t12_eight_fours_rule
bool degree3t14(i64 e, const Degrees& d, i64 T);      // t14_degree3_rule
bool easy288t13(i64 e, const Degrees& d, i64 T);      // t13_W288_easy_rule
bool typed288t13(i64 e, const Degrees& d, i64 T);     // t13_W288_typed_rule
bool w283t12(i64 e, const Degrees& d, i64 T);         // t12_W283_rule
bool w289t13(i64 e, const Degrees& d, i64 T);         // t13_W289_freepart_rule
bool many4(i64 e, const Degrees& d, i64 T);           // t11_many_fours_rule
bool no61t11(i64 e, const Degrees& d, i64 T);         // e61_t11_freepart_rule
bool no61t10(i64 e, const Degrees& d, i64 T);         // e61_t10_freepart_rule
bool frontier12(i64 e, const Degrees& d, i64 T);      // t12_frontier_rule
bool three12(i64 e, const Degrees& d, i64 T);         // t12_three_anchor_rule
bool direct12(i64 e, const Degrees& d, i64 T);        // t12_k4_direct_rule
bool next12(i64 e, const Degrees& d, i64 T);          // t12_next_frontier_rule
bool four13(i64 e, const Degrees& d, i64 T);          // t13_k4_attachments_rule
bool k4next(i64 e, const Degrees& d, i64 T);          // seeded_k4_t11_t12_rule
bool few5(i64 e, const Degrees& d, i64 T);            // t11_few_fives_rule
bool new_rule(i64 e, const Degrees& d, i64 T);        // triangle_incidence_rule
bool free_rule(i64 e, const Degrees& d, i64 T);       // triangle_free_rule
bool isolated_rule(i64 e, const Degrees& d, i64 T);   // triangle_isolated_rule
bool two_fives(i64 e, const Degrees& d, i64 T);       // k4_two_fives_rule
bool t8(i64 e, const Degrees& d, i64 T);              // t8_incidence_allocation
bool no_t8(i64 e, const Degrees& d, i64 T);           // e61_t8_impossibility
bool k4_seed(i64 e, const Degrees& d, i64 T);         // seeded_k4_rule
bool t9free(i64 e, const Degrees& d, i64 T);          // t9_freepart_rule
bool fourlow(i64 e, const Degrees& d, i64 T);         // t10_four_low_rule
bool twofours(i64 e, const Degrees& d, i64 T);        // t10_two_fours_rule
bool t9two(i64 e, const Degrees& d, i64 T);           // t9_two_anchor_strengthened_rule
bool t9one(i64 e, const Degrees& d, i64 T);           // t9_one_anchor_rule
bool t9six(i64 e, const Degrees& d, i64 T);           // t9_six_fours_rule
bool t10clique(i64 e, const Degrees& d, i64 T);       // t10_degree3_clique_rule
bool two288(i64 e, const Degrees& d, i64 T);          // t9_W288_two_anchor_rule
bool catalog_profiles(i64 e, const Degrees& d, i64 T);  // t9_catalog_profiles_rule
bool forcedlow(i64 e, const Degrees& d, i64 T);       // forced_low_adjacency_rule
bool aggregate286(i64 e, const Degrees& d, i64 T);    // seeded_W286_aggregate_rule
bool newk4(i64 e, const Degrees& d, i64 T);           // seeded_k4_attachment_rule

}  // namespace d4g
