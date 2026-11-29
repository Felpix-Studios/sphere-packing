// sign-5746/rank_joint.py (unit U5, started): marked_counts, price and run. Not wired into a stage yet.
#pragma once
#include <string>

#include "layers.hpp"
#include "price_base.hpp"

namespace d4s::price {

// rank_joint.marked_counts(bound, census, edge_weight, triple_weight, profile); profile may be null
js::Value marked_counts(const EdgeBound& bound, const js::Value& census, const Q& edge_weight, const Q& triple_weight, const DegreeProfile* profile);
// rank_joint.run(output, replay, envelope, degree_price, profile_price, independence): writes output/result.json and returns the
// report dictionary (without "status"); returns the line the Python prints through `line`
js::Value rank_joint_run(const std::string& output, bool replay, bool envelope, bool degree_price, bool profile_price, bool independence, std::string* line);

}  // namespace d4s::price
