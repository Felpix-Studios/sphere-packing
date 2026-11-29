// The v32 census as the checkers replay it: the 49-rule classification of the native
// transcript (frontier.py, check_d4_census_rules.py), the context generation (check_d4_enumeration.py).
#pragma once
#include <map>
#include <set>
#include <string>
#include <vector>

#include "json.hpp"
#include "rational.hpp"
#include "rules.hpp"
#include "tables.hpp"

namespace d4g {

constexpr int N22 = 22;

// The 49 rule kinds in the order of the `if/elif` chain of graph22_v32_census.py, the Python census producer that earlier
// versions of the package shipped.
extern const char* const KINDS[49];

// SHA-256 of graph22_v32_census.py as shipped until the Python was removed. The receipt d4/fresh/result.json records the same
// digest in sha256.producer, and the checkers compare the recorded value with this constant.
extern const char* const PRODUCER_SHA256;

struct Survivor {
    i64 e, w, t;
    Degrees seq;
    py::Q price;   // score(e, w, t), an integer-valued Fraction (not divided by the scale)
};

struct Census {
    js::Value proof;                                              // d4/fresh/result.json
    std::map<std::pair<i64, i64>, std::pair<i64, i64>> contexts;  // (E,W) -> (low, upper) from rows.txt
    HullTable table9;                                             // seeded_triangle_table_v9
    HullTable old;                                                // census.Triangles (unseeded)
    std::vector<i64> floors;                                      // hereditary()[:23]
    py::Q scale;
    std::vector<py::Q> weights;                                   // Fraction(w) * scale, integer valued
    py::Q cutoff;                                                 // Fraction(proof['target']) * scale

    Census();
    // check_hashes: the sha256 checks and the context count of frontier.audit
    void load(bool check_hashes);
    py::Q score(i64 e, i64 w, i64 t) const;
};

struct ClassifiedCase {
    i64 e, w, t;
    Degrees seq;
    std::string kind;
    py::Q price;
};

struct Classification {
    std::map<std::string, i64> counts;   // includes 'profiles'
    std::vector<Survivor> survivors;     // kind == 'survives', in transcript order
    std::vector<ClassifiedCase> cases;   // every (profile, t) of the transcript with the rule that fires, in transcript order
};

// Classify every (profile, t) of the transcript. `keep` == nullptr switches all 49 rules on;
// otherwise every rule whose kind is not in `keep` is switched off (replaced by False).
Classification classify_transcript(const Census& c, const std::set<std::string>* keep);

// The KEEP set of check_d4_census_rules.py (the 20 audited rules).
std::set<std::string> keep20();

// The rule of the 49-rule chain that fires first for one (e, degrees, t) (w is sum of C(d,2), as in the
// transcript), with the rules not in `keep` switched off (nullptr: all on). Used by the differential tests.
std::string classify_one(const Census& c, i64 e, const Degrees& seq, i64 t, const std::set<std::string>* keep);

// The 46 predicates of rules 2..47 of the chain as a 0/1 string (differential tests).
std::string predicate_bits(const Census& c, i64 e, const Degrees& seq, i64 t);

// check_d4_enumeration.py: rebuild rows.txt with the producer's context code. Returns the text
// and fills `contexts` and `ew_count`.
std::string build_rows(const Census& c, std::map<std::pair<i64, i64>, std::pair<i64, i64>>& contexts, i64& ew_count);

}  // namespace d4g
