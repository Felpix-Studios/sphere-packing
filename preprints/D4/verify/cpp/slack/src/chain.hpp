// The replay chain of the graph-anchor stage (unit U5): the census classes and the assemble functions of the price_* modules
// under schur/residual-5555 (reverse-5842 up to joint-6221). Every Python module has one C++ file whose first comment names it.
// A Python class that extends another is a C++ class that derives from it; a call of a Python base method by name
// (`Wide.new_low(census, ...)`) is a qualified call (`census.Wide::new_low(...)`).
#pragma once
#include <array>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "census.hpp"
#include "core_orbits.hpp"

namespace d4s::price {

using Histogram = std::array<long, 4>;
// a spectrum entry list: ((edges, triangles, costs), multiplicity), sorted by signature
using Counted = std::vector<std::pair<Signature, long>>;

// ---------------------------------------------------------------- small helpers shared by the modules
js::Value jsig(const Signature& s);                              // [edges, triangles, [costs]]
js::Value jopt_sig(const std::optional<Signature>& s);           // null or jsig
js::Value jhist(const Histogram& h);
js::Value jlist(const std::vector<long>& v);                     // same as jl
js::Value jcounted(const Counted& c);                            // [[signature, count], ...]
js::Value jrow(long a, long b, long c, long d);
js::Value jstrs(const std::vector<std::string>& v);              // a decimal bracket as a JSON list of strings
js::Value jbool(bool b);
js::Value jstr(const std::string& s);
// Python `value == int` for a decoded JSON number (1 == 1.0 == True); false for non-numbers
bool int_eq(const js::Value& v, long long x);
// Python truthiness of a decoded JSON value
bool truthy(const js::Value& v);
// Python tuple(list of ints) element for a decoded JSON value: an int, a bool or an integral float; nullopt otherwise
std::optional<long> py_long(const js::Value& v);
// Python `Fraction(value)` of a decoded JSON number or string
Q jq_of(const js::Value& v);

// sorted(census.rows(limit))
std::vector<Census::RowItem> sorted_rows(Census& census, const Q& limit);
void sort_rows(std::vector<Census::RowItem>& rows);
// len({(edges, wedges)}) == len(rows)
bool unique_slots(const std::vector<Census::RowItem>& rows);

// itertools.product advance: false when the product is exhausted (pools must all be nonempty)
template <class T>
bool product_next(std::vector<size_t>& index, const std::vector<std::vector<T>>& pools) {
    for (size_t pos = pools.size(); pos > 0;) {
        pos--;
        if (++index[pos] < pools[pos].size()) return true;
        index[pos] = 0;
    }
    return false;
}
// all combinations(items, width), in itertools order
std::vector<std::vector<int>> combos(const std::vector<int>& items, size_t width);
// subsets(vertices, cap) of price_tags: widths 0..cap in order
std::vector<std::vector<int>> subsets_up_to(const std::vector<int>& items, long cap);
// sum of popcount(rows[first] & rows[second]) over `edges` divided by three
long triangles_of(const std::vector<unsigned long>& graph, const std::vector<Edge>& edges);

// the Python `Fraction(old[key])` comparisons of the assemble functions
bool feasible_for(const Census& census, long edges, long wedges, long triangles, const Histogram& histogram, const Signature& signature);

// ---------------------------------------------------------------- price_three.eligible_degrees
// calls `body(degrees, histogram)` for every eligible profile (generator order); `body` returns true to stop
using DegreeBody = std::function<bool(const std::vector<long>&, const Histogram&)>;
void eligible_degrees(Census& census, long edges, long wedges, long triangles, const DegreeBody& body);

// ---------------------------------------------------------------- reverse-5842/price_reverse.py
struct ReverseData {
    std::vector<Signature> signatures;
    long reps = 0, attached = 0;
};
// reverse_signatures(zeros, ones, twos, threes, alpha): nullopt for None
const std::optional<ReverseData>& reverse_signatures(long zeros, long ones, long twos, long threes, long alpha);

class Reverse : public Census {
public:
    long forward_feasible = 0;
    Reverse();
    NewLow new_low(long edges, long wedges, long triangles, const Histogram& histogram) override;

private:
    std::map<std::array<long, 7>, NewLow> reverse_cache_;
};

// ---------------------------------------------------------------- three-5860/price_three.py
struct ThreeSpectrum {
    Counted spectrum;
    long representatives = 0;
    std::vector<std::array<long, 2>> masks;
};
const ThreeSpectrum& three_signatures(long core_size, long zeros, long alpha);
bool covered(const Histogram& h);   // histogram[1:] == (0, 3, 5)

class Three : public Reverse {
public:
    Three();
    NewLow new_low(long edges, long wedges, long triangles, const Histogram& histogram) override;
    Counted remaining(long edges, long wedges, long triangles, const Histogram& histogram);

private:
    std::map<std::array<long, 7>, NewLow> three_cache_;
};

// ---------------------------------------------------------------- up-to-eight-5866/price_wide.py
bool within_three(const Histogram& h);   // histogram[1:3] == (0, 3) and histogram[3] <= 5
class Wide : public Three {
public:
    Wide() = default;
    NewLow new_low(long edges, long wedges, long triangles, const Histogram& histogram) override;
    Counted remaining_wide(long edges, long wedges, long triangles, const Histogram& histogram);

private:
    std::map<std::array<long, 7>, NewLow> wide_cache_;
};
js::Value wide_screen();   // price_wide.screen()

// ---------------------------------------------------------------- eight-colors-5866/price_colors.py
struct Spectrum {
    std::optional<Counted> signatures;
    js::Value info;
};
constexpr long CANDIDATE_LIMIT = 250000;
const Spectrum& color_spectrum(const Histogram& histogram, long alpha, long budget = CANDIDATE_LIMIT);

class Colors : public Wide {
public:
    std::map<Histogram, js::Value> color_domains;
    Colors() = default;
    NewLow new_low(long edges, long wedges, long triangles, const Histogram& histogram) override;
    // (signatures or nullopt, info)
    std::pair<std::optional<Counted>, js::Value> color_remaining(long edges, long wedges, long triangles, const Histogram& histogram);

private:
    std::map<std::array<long, 7>, NewLow> colors_cache_;
};
js::Value color_screen();   // price_colors.color_screen()

// eight-colors-5866/assemble_colors.assemble(output, replay)
std::string colors_assemble(const std::string& output, bool replay);


// ---------------------------------------------------------------- nine-5904/price_nine.py
const std::vector<Rows>& checked_cores(long size, long degree);
const Spectrum& spectrum_nine(const Histogram& histogram, long alpha, long budget = CANDIDATE_LIMIT);

class Nine : public Colors {
public:
    js::Value sealed;
    std::map<Histogram, js::Value> nine_domains;
    Nine();
    NewLow new_low(long edges, long wedges, long triangles, const Histogram& histogram) override;
    std::pair<std::optional<Counted>, js::Value> nine_remaining(long edges, long wedges, long triangles, const Histogram& histogram);

private:
    std::map<std::array<long, 7>, NewLow> nine_cache_;
};
js::Value nine_screen();
// nine-5904/assemble_nine.assemble(output, replay)
std::string nine_assemble(const std::string& output, bool replay);

// ---------------------------------------------------------------- ties-5946/price_ties.py
constexpr long CORE_NODE_CAP = 250000;
// four_four(budget=CAP): (signatures or nullopt, info)
struct FourFour {
    std::optional<std::vector<Signature>> signatures;
    js::Value info;
};
const FourFour& four_four(long budget = 250000);
struct CoreDegrees {
    std::optional<std::vector<std::vector<long>>> allocations;
    long nodes = 0;
};
const CoreDegrees& core_degrees(const std::vector<long>& high, long crosses, long active);
// core_budget(table, degrees, edges, alpha, triangles): (passes, bounds dictionary); `floor` is nullopt for Python None
struct CoreBudget {
    bool passes = false;
    js::Value bounds;
    std::optional<long> triangle_floor;
    std::string reason;
};
CoreBudget core_budget(const sign::TriangleTable& table, const std::vector<long>& degrees, long edges, long alpha, long triangles);
long floor_div(long a, long b);

using AnchorKey = std::tuple<long, long, std::vector<long>>;   // (edges, wedges, degrees)
extern const std::map<AnchorKey, std::pair<long, long>> TIE_ANCHORS;   // price_ties.ANCHORS
using GateFn = std::function<NewLow(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram)>;

class Ties : public Nine {
public:
    js::Value parent;
    Ties();
    // Ties.check_tie (cached): the gate dictionary
    const js::Value& check_tie(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram);
    virtual NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram);
    std::optional<Witness> witness(long edges, long wedges, long triangles) override;
    // the loop of Ties.witness / Tags.witness / Four.witness / Bulk.witness / Incidence.witness: cases += 1, then the first
    // eligible degree list that `admissible_degree` admits
    std::optional<Witness> admitted_witness(long edges, long wedges, long triangles);

private:
    std::map<std::tuple<long, long, long, std::vector<long>>, js::Value> tie_cache_;
};
js::Value ties_screen();
std::string ties_assemble(const std::string& output, bool replay);

// price_tags.price_slots(census, limit, gate): (slot count, profiles as JSON objects)
std::pair<long, js::Value> price_slots(Census& census, const Q& limit, const GateFn& gate);


// ---------------------------------------------------------------- tags-5975/price_tags.py
struct TagAnchor {
    long triangles, ones;
    Histogram histogram;
};
extern const std::map<AnchorKey, TagAnchor> TAG_ANCHORS;   // price_tags.ANCHORS
struct TagSpectrum {
    std::optional<Counted> signatures;
    js::Value info;
};
const TagSpectrum& checked_spectrum(const Histogram& histogram, long alpha);

class Tags : public Ties {
public:
    js::Value sealed;
    Tags();
    const js::Value& check_tags(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram);
    NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) override;
    std::optional<Witness> witness(long edges, long wedges, long triangles) override;

private:
    std::map<std::tuple<long, long, long, std::vector<long>>, js::Value> tags_cache_;
};
js::Value tags_screen();
std::string tags_assemble(const std::string& output, bool replay);


// ---------------------------------------------------------------- four-6047/price_four.py and assemble_four.py
struct FourKey {
    long triangles, ones;
    Histogram histogram;
};
extern const std::map<AnchorKey, FourKey> FOUR_KEYS;   // price_four.KEYS
struct LowSpectrum {
    std::optional<std::vector<Signature>> signatures;
    js::Value info;
};
LowSpectrum low_spectrum(const Histogram& histogram);
struct CoreCheck {
    js::Value json;
    bool survives = false, incomplete = false;
    long core_allocations = 0;                // meaningful when !incomplete
    std::map<std::string, long> failures;     // meaningful when !incomplete
};
// check_core(census, edges, allowance, degrees, signature)
CoreCheck check_core(const Census& census, long edges, long allowance, const std::vector<long>& degrees, const Signature& signature);

class Four : public Tags {
public:
    js::Value fallback;
    Four();
    NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) override;
    std::optional<Witness> witness(long edges, long wedges, long triangles) override;
};
js::Value four_screen();
std::string four_assemble(const std::string& output, bool replay);
constexpr long GAIN_GATE_DEN = 1000000000000000L;   // GAIN_GATE = Fraction(1, 10**15)
Q gain_gate();

// ---------------------------------------------------------------- rank-6010/price_rank.py, sole-6051/price_sole.py, rank-6080/assemble_rank.py
Options strengthened(const Options& options, const std::vector<long>& floors);
long nonneighbor_budget(long size, long edges, long wedges, long triangles);
std::optional<long> minorant_floor(long edges, long wedges, long maximum);
std::vector<long> rank_minorant(const std::vector<long>& floors);

struct RankCosts {
    long rank_and_balanced_floor = 0, old_nonneighbor_floor = 0, new_nonneighbor_floor = 0, budget = 0;
    std::optional<long> rank_minorant_triangle_floor;
};
js::Value rank_costs_json(const RankCosts& c);

class Hereditary : public Four {
public:
    js::Value independent;
    std::vector<long> rank_floors;
    Hereditary();
    const Options& options(long edges, long triangles) override;
    virtual std::optional<long> slot_floor(long edges, long wedges);
    virtual RankCosts costs(long edges, long wedges, long triangles, const std::vector<long>& degrees);   // Rank.costs
    std::optional<Witness> witness(long edges, long wedges, long triangles) override;

private:
    std::map<std::array<long, 2>, Options> hereditary_options_;
};
// price_rank.scan(census, limit)
js::Value scan(Hereditary& census, const Q& limit);
// price_sole.profile_price(census, edges, wedges, triangles, degrees)
struct ProfilePrice {
    js::Value json;
    bool excludes_tie = false;
    long rank_sum = 0, old_nonneighbor_budget = 0, rank_only_triangle_floor = 0;
};
ProfilePrice profile_price(Census& census, long edges, long wedges, long triangles, const std::vector<long>& degrees);
// assemble_rank.all_prices(census, tally)
js::Value all_prices(Hereditary& census, const js::Value& tally);
std::string rank_assemble(const std::string& output, bool replay);


// ---------------------------------------------------------------- small-6116/price_small.py helpers
struct TypedProfile {
    std::array<long, 4> row{};
    std::vector<long> degrees;
    Histogram histogram{};
};
js::Value typed_json(const TypedProfile& p);   // {"row": [...], "degrees": [...], "histogram": [...]}
// typed_profiles(census, records, credit): the checked profiles of a tied frontier
std::vector<TypedProfile> typed_profiles(const Census& census, const js::Value& records, const Q& credit);
js::Value small_load_parent();   // price_small.load_parent (thresholds-6091/review-1)
using LimitMap = std::map<AnchorKey, long>;
LimitMap inherited_limits(const js::Value& parent);
js::Value ceiling_coverage(Hereditary& census, const js::Value& tally, const Q& limit);

// ---------------------------------------------------------------- thresholds-6091/price_thresholds.py
class Bulk : public Hereditary {
public:
    std::shared_ptr<LimitMap> limits;   // the Python dict, shared by reference
    std::set<std::pair<long, long>> bulk_slots;
    Bulk(const js::Value& parent, std::shared_ptr<LimitMap> shared);
    NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) override;
    std::optional<Witness> witness(long edges, long wedges, long triangles) override;
    void refresh_slots();   // bulk_slots = {key[:2] for key in limits}
};
std::string thresholds_assemble(const std::string& output, bool replay);

// ---------------------------------------------------------------- incidence-6144/price_incidence.py and below
struct Forced {
    js::Value json;
    bool has_reason = false;
    std::string reason;
    long forced_triangles = 0;
};
const Forced& forced_graph(long edges, long deleted_floor, const std::vector<long>& degrees);

class Incidence : public Bulk {
public:
    long pair_floor = 0;
    explicit Incidence(const js::Value& parent);
    NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) override;
    std::optional<Witness> witness(long edges, long wedges, long triangles) override;
};
std::string incidence_assemble(const std::string& output, bool replay);

struct IncidenceBudget {
    js::Value json;
    bool has_reason = false;
    long triangle_floor = 0;
};
IncidenceBudget incidence_budget(long edges, const std::vector<long>& floors, const std::vector<long>& degrees);
js::Value sealed_incidence();   // price_cohort.sealed_incidence

class Cohort : public Incidence {
public:
    Cohort(const js::Value& parent, const js::Value& old);
    NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) override;
};
std::string cohort_assemble(const std::string& output, bool replay);

js::Value pointwise_classes(long edges, const std::vector<long>& floors, const std::vector<long>& degrees);
js::Value sealed_cohort();   // price_pointwise.sealed_cohort
class Pointwise : public Cohort {
public:
    Pointwise(const js::Value& parent, const js::Value& pair, const js::Value& old);
    NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) override;
};
std::string pointwise_assemble(const std::string& output, bool replay);

js::Value mixed_budget(long edges, const std::vector<long>& floors, const std::vector<long>& degrees);
js::Value sealed_pointwise();   // price_mixed.sealed_pointwise
class Mixed : public Pointwise {
public:
    Mixed(const js::Value& parent, const js::Value& pair, const js::Value& cohort, const js::Value& old);
    NewLow admissible_degree(long edges, long wedges, long triangles, const std::vector<long>& degrees, const Histogram& histogram) override;
};
std::string mixed_assemble(const std::string& output, bool replay);

// ---------------------------------------------------------------- incidence-6144/joint-6221/price_joint.py
long wedge_cap(long edges, long one_deleted, long two_deleted);
struct CountPrice {
    Q score;
    long edges = 0, ones = 0;
};
std::optional<CountPrice> next_count_price(long floor_edges, long ceil_edges, long floor_ones, long ceil_ones, const Q& edge_cost, const Q& one_cost, const Q& cutoff);
// price_joint.run(output, replay, stage): writes output/initial.json and output/result.json and returns the line the Python prints
std::string joint_run(const std::string& output, bool replay, const std::string& stage);

}  // namespace d4s::price
