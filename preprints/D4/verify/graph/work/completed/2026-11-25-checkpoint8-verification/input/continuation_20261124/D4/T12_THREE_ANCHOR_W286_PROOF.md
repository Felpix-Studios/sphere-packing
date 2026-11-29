# Excluding the three-anchor profile at E61,W286,T12

The profile is7^3,6^9,5^7,4^3 on22 vertices, with61 edges,286 wedges,
triangle count12, and independence number at most five. This proof uses
the frozen sixth seed table and the exact free-part/type framework
proved in T12_FRONTIER_PROOF.md. No new inequality is introduced here.

Its three degree-four vertices imply a nonempty triangle-free part U,
because each has triangle incidence at most one and needs at least two
free neighbors. The free part is contained in the three degree-four and
seven degree-five vertices, so |U|<=10 and |H|>=12. The complete alpha-four
triangle-free graph/degree cover therefore applies. It checks every one
of126215 assignments and produces1227 general necessary cases.

Retain precisely those cases with at most three ambient-degree-four
vertices and at most seven ambient-degree-five vertices. Exactly246
cases remain. The filter does not discard a possible graph; the counts
are upper limits on free vertices, and all remaining vertices are assigned
the corresponding residual ambient degree counts in H.

For each case, the unchanged pure generators t12_frontier_cover.py and
t12_frontier_constraints.py reconstruct the necessary type system of
T12_FRONTIER_PROOF.md. The variables are nonnegative type multiplicities.
All population, ambient degree, triangle incidence, free-neighbor,
neighborhood-budget, induced-subgraph and independent-union constraints
are exactly the previously proved ones. The triangle table is frozen at
digest83085c80f236de8395b57de7f1fb2da148f4396c62d88f607f2586dc9a9b38b4.

The file t12_three_anchor_exact_duals.json supplies a positive integer
Farkas multiplier vector for every one of the246 systems. Replay
regenerates the complete ordered case list and every integer matrix;
case and matrix hashes are checked. For every certificate it verifies
yA>=0 coordinatewise and yb<0. A hypothetical nonnegative solution of
Ax<=b would then satisfy0<=yAx<=yb<0, impossible. No floating-point
solver conclusion is used for acceptance.

The finite cover and246 exact contradictions exclude this profile in
full. The other minimum-price four-anchor profile is a separate case
and is not excluded by this proof. A changed global ceiling is counted
only after the complete census and outward-rounded branch maximum.
