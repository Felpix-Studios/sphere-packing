// Shared declarations of the step 25 port (check_d4_census_rule_proofs.py and the producer modules it runs).
#pragma once
#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "catalog.hpp"
#include "json.hpp"
#include "paths.hpp"
#include "tables.hpp"
#include "t12.hpp"
#include "typesys.hpp"

namespace d4g {
namespace s25 {

std::string find_compiler();   // $CXX, else the first of g++, c++, clang++ on PATH (empty when none)

// Everything the rules share: the tables the checker builds (seed6, seed7, seed8 and the unseeded census table), the
// hereditary floors, the catalogue, and the scratch folder for formulas, proofs and compiled helpers.
struct Ctx {
    const Paths& P;
    bool second = false;                 // --second-checker
    Catalog cat;
    std::vector<i64> floors;             // census.hereditary()[:23]
    HullTable t6, t7, t8, old;
    std::string scratch;                 // folder for formulas, proofs and compiled programs
    std::string compiler;                // c++, g++ or clang++ (or $CXX)
    std::string rup_checker;             // compiled rup_check (set on first use)
    Ctx();
    std::string data(const char* name) const;   // continuation_20261124/D4/<name>
    std::string root(const char* name) const;   // continuation_20261124/root/<name>
};

// One case dictionary of the T12 and E61 covers (the keys that t12_*_cover.py and e61_t11_freepart_cover.py build).
struct Z {
    i64 u = 0, h = 0, catalog_graph = 0;
    std::vector<i64> ambient, ext, degrees_U, independent;
    std::vector<std::pair<i64, std::vector<i64>>> allowed;   // allowed_union_sizes (E61 only)
    // keys added by enrich (T12 covers)
    std::vector<std::pair<i64, i64>> u_edges;
    std::vector<i64> hdeg;
    i64 T = 0, alphaH = 0, eh = 0;
    std::vector<i64> H_incidence_budgets;
};
struct Cover {
    std::vector<Z> cases;
    OrderedCounter counts;
    FloorMap Q;
};
enum class Kind { Frontier, Complete, Seed8 };

// t12_frontier_cover / t12_complete_freepart_cover / t12_seed8_freepart_cover enumerate_cases (umax 10 or 13). The
// count assertions of the three modules are made by the caller through the functions below.
Cover cover_t12(const Ctx& C, const Lower& lower, int umax);
void assert_cover_frontier(const Cover& c);
void assert_cover_complete(const Cover& c);
void assert_cover_seed8(const Cover& c);
// eligible_cases(cases, profile) with the assertions of the module `kind`
std::vector<i64> eligible_cases(const Cover& c, const std::vector<i64>& profile, Kind kind);
// enrich(case, profile)
Z enrich_t12(const Ctx& C, const Z& c, const std::vector<i64>& profile);
TypeCase type_case(const Z& z);
std::string canonical_z(const Z& z);                       // json.dumps(z, sort_keys=True, separators=(',', ':'))
// the constraints of t12_frontier_constraints (h >= 12) and t12_complete_freepart_constraints (h >= 9)
TypeSystem constraints_t12(const Z& z, const Lower& lower, const FloorMap& Q, Kind kind);

// e61_t11_freepart_cover.enumerate_cases
Cover cover_e61(const Ctx& C, const Lower& lower);
// t13_W288_three_anchor_cover.cover and t13_W289_freepart_cover.cover (cases as FreeCase with T = 13)
struct Cover13 {
    std::vector<FreeCase> cases;
    OrderedCounter counts;
    FloorMap Q;
};
Cover13 cover_w288(const Ctx& C, const Lower& lower);
Cover13 cover_w289(const Ctx& C, const Lower& lower);

FloorMap minima(const Lower& lower);                        // {(n, a): min(...)} for n in range(23), a in 1..5
i64 lower_at(const Lower& lower, int n, int a, i64 e);      // table.lower[n, a, e]
bool counts_equal(const OrderedCounter& c, const std::vector<std::pair<std::string, i64>>& want);   // dict ==

// canonical hashes of the certificate checks
std::string canonical_system(const TypeSystem& S);
std::string canonical_scalar_system(const ScalarSystem& S);
std::string canonical_flow_system(const FlowSystem& F);

// The integer Farkas certificate checks of the rule modules, with the Python's type and range tests.
struct Dual {
    std::vector<i64> rows;
    std::vector<py::Q> weights;
    std::vector<i64> w64;      // the weights that fit in 62 bits (all of them when `small`)
    bool small = true;
};
Dual parse_dual(const js::Value& yy, size_t height);
bool columns_nonneg_dense(const Dual& D, size_t width, const std::vector<std::vector<i64>>& A);
bool columns_nonneg_sparse(const Dual& D, size_t width, const std::vector<SparseRow>& rows);
py::Q dual_dot(const Dual& D, const std::vector<i64>& b);
// sum(y*b[j]) == stated (< 0 when negative_required)
bool dot_matches(const py::Q& rhs, const js::Value& stated, bool negative_required);
// the five checks that every dense certificate of the T12 rules makes, after case_sha256 and matrix_sha256
void check_dense_certificate(const js::Value& e, const std::string& case_hash, const std::string& matrix_hash, size_t ntypes,
                             const std::vector<std::vector<i64>>& A, const std::vector<i64>& b);

// the formulas
using Printer = std::function<void(const std::string&)>;

}  // namespace s25
}  // namespace d4g
