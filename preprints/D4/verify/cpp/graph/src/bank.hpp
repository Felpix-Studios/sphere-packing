// The W286 anchor banks (steps 17, 19, 20): w286_batch.py (prepare, matrix, validate, read_prefix, verify,
// summarize), w286_two_anchor.py (representatives, sparse_certificate), w286_matching.py, w286_profiles.py
// (close_two, chunks), w286_lift.py (verify mode), coverage.py (closed_w286), the independent cover of
// audit_d4_t13_W287_reduction.py (full_cover, verify_map) and t13_W287_proof_common.check_maps.
// Only the verify paths run in the package check. The solver proposals (generate mode) are not ported.
#pragma once
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "catalog.hpp"
#include "fpart.hpp"
#include "json.hpp"
#include "typesys.hpp"

namespace d4g {

// save(path, value): the check scripts patch it to compare with the shipped file instead of writing.
using SaveFn = std::function<void(const std::string& path, const js::Value& value)>;

extern const char* const OLD;   // 'w286-two-anchor-v2/uncovered.json'

std::string identity(const js::Value& data);   // sha256 of json.dumps(data, sort_keys=True, separators=(',', ':'))

struct Prepared {
    js::Value cover;
    std::vector<FreeCase> cases;
    std::unique_ptr<Propagated> prop;
    FloorMap floors;
    std::map<i64, js::Value> old;       // the scalar certificates of w286-two-anchor-v2/uncovered.json by case
    const Lower& lower() const { return prop->table.lower; }
};

// w286_batch.prepare(anchors)
Prepared prepare(int anchors = 2);
js::Value cases_json(const std::vector<FreeCase>& cases);

// audit_d4_t13_W287_reduction.full_cover: the independent complete cover. Fills `counts` (insertion order).
std::vector<FreeCase> full_cover(const std::vector<i64>& profile, const FloorMap& Q, const Catalog& catalog, OrderedCounter& counts);
// w286_two_anchor.representatives: (sorted representatives, maps as a JSON array of {case, representative, permutation})
void representatives(const std::vector<FreeCase>& cases, const Catalog& catalog, std::vector<i64>& reps, js::Value& maps);
// t13_W287_proof_common.check_maps (returns len(maps)) and audit_d4_t13_W287_reduction.verify_map
i64 check_maps(const std::vector<FreeCase>& cases, const js::Value& maps);
void verify_map(const std::vector<FreeCase>& cases, const js::Value& entry, i64& case_index, i64& representative);

std::string analytic(const FreeCase& c, bool match);   // w286_batch.analytic: "" when none

// w286_batch.validate (match enables the saturated two-edge matching scope)
void validate(i64 index, const FreeCase& c, const Prepared& P, const js::Value* prior, const js::Value& record, bool match = false);
// w286_batch.read_prefix / verify / summarize
std::vector<js::Value> read_prefix(const std::string& path, const Prepared& P);
void bank_verify(const std::string& out, const Prepared& P, const SaveFn& save);
void summarize(const std::string& out, const js::Value& cover, const std::vector<FreeCase>& cases, const std::vector<js::Value>& records,
               const SaveFn& save);

// w286_matching
bool saturated_matching(const FreeCase& c);
js::Value matching_inventory(const js::Value& cover, const std::vector<FreeCase>& cases, const FloorMap& floors);

// w286_profiles
std::vector<js::Value> chunks(const std::string& path, const Prepared& P);
void close_two(const std::string& out, const Prepared& P, const js::Value& matches, const SaveFn& save);

// w286_lift.main in verify mode (prints the summary dict as Python's print does)
void lift_verify(const std::string& out, const SaveFn& save);

// coverage.closed_w286: returns true (and the summary in `summary`) when the profile is closed, false for None
bool closed_w286(const std::string& job, int anchors, js::Value& summary);

// step entry points
int step17(const std::vector<std::string>& args);
int step19(const std::vector<std::string>& args);
int step20(const std::vector<std::string>& args);

}  // namespace d4g
