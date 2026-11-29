// profile-5794/price_profiles.py (unit U5, started): exact_price and run. Not wired into a stage yet.
#pragma once
#include <string>

#include "layers.hpp"
#include "price_base.hpp"

namespace d4s::price {

// price_profiles.run(output, replay, vertex_budgets, leaf_budgets, core_budgets, path_budgets): `replay` is the name of the sealed
// receipt below profile-5794 ("paths-1", ...) or empty; writes output/result.json; returns the report (without "status")
js::Value profiles_run(const std::string& output, const std::string& replay, bool vertex_budgets, bool leaf_budgets, bool core_budgets, bool path_budgets,
                       std::string* line);

}  // namespace d4s::price
