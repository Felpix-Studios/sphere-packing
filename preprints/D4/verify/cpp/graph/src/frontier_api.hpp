// The census replay that steps 4 and 5 of the D4 package check need: the C++ port of frontier.audit()
// (verify/graph/work/completed/2026-11-25-checkpoint8-verification/frontier.py). Link bin/libd4graph.a
// (made by `sh build.sh lib`) and the common/ objects of the consumer.
#pragma once
#include "json.hpp"

namespace d4g {

// Replays the v32 census classification of the native transcript with all 49 rules and returns the value of
// frontier.audit() (keys status, target_price, cheaper_by_context, cheaper_rows, at_target).
// Finds the package root from the running binary (the first ancestor folder that holds verify/graph).
// Throws a py::Exception when any check of the audit fails (digest, rule order, counts, survivors).
js::Value frontier_audit();

}  // namespace d4g
