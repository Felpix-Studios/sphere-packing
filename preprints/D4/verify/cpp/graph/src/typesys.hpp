// The W286/W287 necessary type systems and their edge-flow extensions, in the producer's version
// (t13_W287_*.py, shape_caps.extend_flow) and in the independent version (independent_*.py),
// with the exact certificate checks (t12_duals.certify, w286_two_anchor.sparse_certificate).
#pragma once
#include <array>
#include <string>
#include <vector>

#include "catalog.hpp"
#include "t12.hpp"

namespace d4g {

struct Type3 {
    i64 pat, d, t;
    bool operator==(const Type3& o) const { return pat == o.pat && d == o.d && t == o.t; }
};

// Row of a sparse system: a Python dict {column: value} (insertion order, no zero values).
using SparseRow = std::vector<std::pair<i64, i64>>;

// (types, A, b, labels, removed) of t13_W287_neighbor_constraints / independent_neighbor_constraints.
struct ScalarSystem {
    std::vector<Type3> types;
    std::vector<std::vector<i64>> A;
    std::vector<i64> b;
    std::vector<std::string> labels;
    std::vector<i64> removed;
    bool operator==(const ScalarSystem& o) const {
        return types == o.types && A == o.A && b == o.b && labels == o.labels && removed == o.removed;
    }
};

// (types, pairs, rows, rhs, names) of t13_W287_edgeflow.constraints / independent_edgeflow_constraints.
struct FlowSystem {
    std::vector<Type3> types;
    std::vector<std::pair<i64, i64>> pairs;
    std::vector<SparseRow> rows;
    std::vector<i64> rhs;
    std::vector<std::string> names;
};

TypeCase type_case_of(const FreeCase& c);
// compatible(a, b, Q, T) of t13_W287_neighbor_constraints (producer) or independent_neighbor_constraints (independent)
bool type_compatible(const Type3& a, const Type3& b, const FloorMap& Q, i64 T, bool independent);

// t13_W287_freepart_cover.constraints (producer) and independent_type_constraints.reconstruct
TypeSystem type_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q);
TypeSystem type_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q);

// t13_W287_neighbor_constraints.constraints / independent_neighbor_constraints.reconstruct_stronger
ScalarSystem neighbor_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q);
ScalarSystem neighbor_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q);

// t13_W287_clique_constraints.constraints, t13_W287_attachment_constraints.constraints and
// independent_W287_constraints.necessary_types(clique=True) (the types only matter to the CNF builders)
ScalarSystem clique_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q);
ScalarSystem attachment_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q);
ScalarSystem clique_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q);
// t13_W287_edgeflow.constraints / independent_edgeflow_constraints.reconstruct_flow
FlowSystem flow_constraints(const FreeCase& z, const Lower& lower, const FloorMap& Q);
FlowSystem flow_reconstruct(const FreeCase& z, const Lower& lower, const FloorMap& Q);

// shape_caps.extend_flow: the producer flow system plus one-triangle capacity rows; base_rows = rows before the extension.
FlowSystem extend_flow(const FreeCase& z, const Lower& lower, const FloorMap& Q, size_t& base_rows);
// w286_batch.independent_capacity_rows: the extension rows again, computed independently, with labels.
std::vector<std::pair<SparseRow, std::string>> independent_capacity_rows(const std::vector<Type3>& types, const std::vector<std::pair<i64, i64>>& pairs,
                                                                         const FreeCase& z, const FloorMap& floors);

bool same_row(const SparseRow& a, const SparseRow& b);   // dict equality: order-insensitive

// fingerprints: sha256 of the compact JSON of [types, matrix, rhs] and [[types, pairs], rows, rhs]
std::string scalar_fingerprint(const std::vector<Type3>& types, const std::vector<std::vector<i64>>& rows, const std::vector<i64>& rhs);
std::string flow_fingerprint(const std::vector<Type3>& types, const std::vector<std::pair<i64, i64>>& pairs, const std::vector<SparseRow>& rows,
                             const std::vector<i64>& rhs);

// w286_two_anchor.sparse_certificate (decoded JSON dual)
bool sparse_certificate(const std::vector<SparseRow>& rows, const std::vector<i64>& rhs, size_t width, const js::Value& dual);

}  // namespace d4g
