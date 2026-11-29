// The census classes of the graph-anchor chain (unit U5): cubic-5824/test_incumbent.py (Census, profiles) and the helpers of
// cubic_masks.py that the price_* modules share. The Python subclasses (Reverse, Three, Wide, Colors, Nine, Ties, Tags, Four, ...)
// are in chain.hpp. `new_low`, `options` and `witness` are virtual like the Python methods that the subclasses override; a call
// of a Python base method by name (`Wide.new_low(census, ...)`) is a qualified call here (`census.Wide::new_low(...)`).
#pragma once
#include <flint/fmpq.h>
#include <flint/fmpz.h>

#include <array>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <tuple>
#include <vector>

#include "layers.hpp"
#include "price_base.hpp"
#include "price_cubic.hpp"
#include "sign_graph.hpp"

namespace d4s::price {

constexpr long NEAR = 23, INDEPENDENCE = 5;
constexpr long NODE_LIMIT = 3000000;

// math.comb: ValueError for a negative argument (comb_long returns 0 there)
inline long comb(long n, long k) {
    if (n < 0) throw py::ValueError("n must be a non-negative integer");
    if (k < 0) throw py::ValueError("k must be a non-negative integer");
    return comb_long(n, k);
}
inline int popcount(unsigned long x) { return __builtin_popcountl(x); }
inline bool eq_str(const js::Value& v, const char* s) { return v.is_str() && v.s == s; }

inline Q qfloor_q(const Q& x) {
    fmpz_t n;
    fmpz_init(n);
    fmpz_fdiv_q(n, fmpq_numref(x.v), fmpq_denref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
inline Q qceil_q(const Q& x) {
    fmpz_t n;
    fmpz_init(n);
    fmpz_cdiv_q(n, fmpq_numref(x.v), fmpq_denref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
inline Q qlcm_den(const Q& a, const Q& b) {
    fmpz_t l;
    fmpz_init(l);
    fmpz_lcm(l, fmpq_denref(a.v), fmpq_denref(b.v));
    Q r = Q::from_fmpz(l);
    fmpz_clear(l);
    return r;
}
inline Q qnum(const Q& x) {
    fmpz_t n;
    fmpz_init_set(n, fmpq_numref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
inline Q qden(const Q& x) {
    fmpz_t n;
    fmpz_init_set(n, fmpq_denref(x.v));
    Q r = Q::from_fmpz(n);
    fmpz_clear(n);
    return r;
}
inline js::Value jl(const std::vector<long>& v) {
    js::Value a = js::Value::array();
    for (long x : v) a.push(js::Value::integer(x));
    return a;
}
long lcm_range(long n);

// ---------------------------------------------------------------- cubic_masks.py
using Edge = std::pair<int, int>;
std::vector<unsigned long> adjacency(int size, const std::vector<Edge>& edges);
struct Orbit {
    unsigned mask;
    std::vector<Edge> edges;
    std::vector<unsigned long> neighbors;
};
struct Orbits {
    std::vector<Orbit> representatives;
    long legal = 0, invalid = 0;
};
const Orbits& orbits(long size);
// returns false for Python None; `slack` is the independence slack
bool independent_costs(const std::vector<unsigned long>& neighbors, const std::vector<long>& stubs, long slack, Costs& out);
void combinations(const std::vector<int>& items, size_t width, size_t start, std::vector<int>& current, std::vector<std::vector<int>>& out);
bool feasible_signature(const sign::TriangleTable& table, const std::map<long, long>& floors, long population, long alpha, long edges, long triangles, long wedges,
                        long maximum, const std::array<long, 4>& histogram, const Signature& signature);

// ---------------------------------------------------------------- test_incumbent.py
using Options = std::map<long, std::array<long, 3>>;   // degree -> (removed, nonneighbor, balanced)
// profiles(...): calls `emit` for every sorted profile in the order of the Python generator; `emit` returns true to stop the walk
bool profiles(long maximum, long degree_total, long wedges, const std::vector<long>& prefix, const Options& costs, const std::vector<long>& budgets,
              const std::function<void()>& visit, const std::function<bool(const std::vector<long>&)>& emit);

struct Witness {
    long edges = 0, wedges = 0, triangles = 0, ones = 0;
    std::vector<long> degrees;
    std::array<long, 4> histogram{};
    std::optional<Signature> signature;
};
js::Value witness_json(const Witness& w);

using NewLow = std::pair<bool, std::optional<Signature>>;

class Census {
public:
    js::Value base, frozen;
    std::map<long, long> floors;
    std::map<long, std::pair<long, long>> degree_caps;
    long floor = 0;
    Q scale, edge_cost, triple_cost, incumbent;
    sign::TriangleTable table{NEAR};
    long visits = 0, old_profiles = 0, cases = 0, oversized = 0;

    Census();
    virtual ~Census() = default;
    Census(const Census&) = delete;
    Census& operator=(const Census&) = delete;

    void visit();
    std::pair<Q, long> price(long edges, long wedges, long triangles) const;
    struct RowItem {
        Q score;
        long edges, wedges, triangles;
    };
    std::vector<RowItem> rows(const Q& limit);
    virtual const Options& options(long edges, long triangles);
    bool old_low(long edges, long wedges, long triangles, long zeros, long ones, long twos);
    virtual NewLow new_low(long edges, long wedges, long triangles, const std::array<long, 4>& histogram);
    long allowed_triangle_max(long edges, long wedges, const Q& limit) const;
    virtual std::optional<Witness> witness(long edges, long wedges, long triangles);
    Witness make_witness(long edges, long wedges, long triangles, const std::vector<long>& degrees, const std::array<long, 4>& histogram,
                         const std::optional<Signature>& signature) const;

private:
    std::map<std::array<long, 2>, Options> options_cache_;
    std::map<std::array<long, 6>, bool> old_cache_;
    std::map<std::array<long, 7>, NewLow> new_cache_;
};

// test_incumbent: histogram of a sorted degree list for degrees 0..3
inline std::array<long, 4> low_histogram(const std::vector<long>& degrees) {
    std::array<long, 4> h{};
    for (long d : degrees)
        if (0 <= d && d < 4) h[(size_t)d]++;
    return h;
}

// price_cubic.reprice(census, reserve): the tally dictionary (Fractions as strings); `census.witness` is virtual
js::Value reprice(Census& census, const Q& reserve);

}  // namespace d4s::price
