# Complete free-part cover for the next five T12 profiles

Throughout, the graph has22 vertices,61 edges, independence number at
most five, exactly12 triangles, degrees in[4,7], at least one vertex of
degree four, and the inherited20-vertex edge floor48. The sixth exact
triangle table is used. Its unrestricted alpha-four floors at orders
14,15,16,17 are4,7,9,11; at21 vertices and edge counts54,55,56,57 its
alpha-five floors are9,8,7,7.

## Complete scope of the free part

Let U comprise the vertices in no triangle, and let H be its complement.
Every degree-four vertex belongs to at most one triangle and, by the
general free-neighbor inequality, has at least two free neighbors. Thus
U is nonempty. Only ambient degrees four and five can be free. Their
H-neighborhoods have weighted triangle-incidence budgets respectively
one and three, by the closed-neighborhood complement bounds. An
independent five-set in U would have to cover every triangle-bearing
vertex but could cover total triangle incidence at most15, below36.
Therefore alpha(U)<=4. Since q(14,4)>=4, no fourteen of these vertices
can be triangle-free, and hence |U|<=13. The complete certified catalog
covers every possible free graph of these orders.

No K5 is possible. A vertex of degree4,5,6,7 has triangle-incidence
upper bound1,3,4,3 respectively. For degrees4 and5 use the
closed-neighborhood complement floors11 and9; for degrees6 and7 use
the21-vertex deletion floors8 and9. Every vertex of a K5 would lie in
six triangles. This argument applies for every possible size of U,
including11,12 and13; it removes the earlier |H|>=12 restriction.

A free degree-four vertex has U-degree at least three; a free degree-five
vertex has U-degree at least two. Every U-neighborhood is independent,
so U-degree is at most four. Enumerate all catalog representatives of
orders1..13, then every ambient-degree coloring that marks any subset of
vertices of U-degree at least three as degree four, with all others
degree five. No quotient is taken on the degree colorings.

For each independent I in U, let a=|I|, let r be the number of its
vertices with positive H-degree, and let y be the size of the union of
their H-neighborhoods. The full interval max k_u<=y<=min(|H|,sum k_u)
is tested against

    ceil(y/min(3,r)) + q(|H|-y,5-a) <= 12.

The first term is zero for r=0. Each triangle meets the H-neighborhood
of one free vertex in at most one vertex, so the first term counts
distinct triangles meeting the union. The complement contributes the
second term, disjointly. If a=4 this complement is a clique and has at
most four vertices, since K5 is impossible. These are necessary
conditions for every overlap pattern.

The exact complete enumeration checks1029 catalog representatives,
rejects352 for minimum U-degree, and checks319303 degree colorings.
Exactly317937 fail an independent-union test, leaving1366 general cases.
The complete catalog is independently reconstructed from all10089
explicit augmentation maps before this enumeration.

## Five degree profiles and exact linear exclusions

The profiles and retained case counts are:

* W285, two anchors:7^2,6^11,5^6,4^3;34 cases.
* W285, three anchors:7^3,6^8,5^9,4^2;1093 cases.
* W284, one anchor:7,6^13,5^5,4^3;5 cases.
* W284, two anchors:7^2,6^10,5^8,4^2;664 cases.
* W284, three anchors:7^3,6^7,5^11,4;821 cases.

A profile retains exactly those cases whose free ambient degree counts
do not exceed the profile counts. For every retained case, the necessary
type system is the already proved system in T12_FRONTIER_PROOF.md,
with types(P,d,t), exact populations, degree counts, triangle incidence,
H-neighbor counts, free-vertex incidence budgets, and complete
independent-union range inequalities. Its proof does not need |H|>=12:
the present cover has |H|>=9 and the no-K5 result above supplies the same
clique-complement restriction. All other formulas are unchanged.

There are2617 profile/case pairs. Of these,2614 have positive integer
Farkas vectors. Replay reconstructs every integer matrix A and vector b,
then checks yA>=0 coordinatewise and yb<0 exactly. Nonnegative real
type multiplicities satisfying Ax<=b would imply0<=yAx<=yb<0, a
contradiction. No floating-point feasibility status is accepted.

The three remaining pairs are all global case1: U is a five-cycle,
each free vertex has ambient degree five and H-degree three. They occur
in the two-anchor W285 and the one- and two-anchor W284 profiles. The
necessary type inequalities alone have feasible solutions here, so a
full graph refutation is used instead.

## Necessary C5 graph formulas and complete relabeling

The fixed five-cycle edges are02,03,13,14,24. These are exactly the
catalog representative of case1. All five vertices have ambient degree
five. The17 H vertices are labeled in nonincreasing ambient degree order;
their degrees are the remaining profile multiset. Degree-seven pairs are
adjacent by the inherited20-vertex edge floor48. Every other H or
U-to-H edge is an unrestricted Boolean variable.

Exact cardinality formulas enforce the ambient degrees. All triples
meeting U are forbidden to be triangles. Every H triangle is represented
by a Boolean variable equivalent in both directions to its three edges,
and exactly12 of them are required. Every six-set must contain an edge,
which is precisely alpha<=5. Every H vertex has positive triangle
incidence, with lower bound max(1,d-5) and upper bound1,3,4,3 for
ambient degrees4,5,6,7 respectively.

Each free cycle vertex has exactly three H neighbors and incidence budget
three. All three neighbors are triangle-bearing, so each has incidence
exactly one. For every U-to-H edge, the CNF therefore requires that its
H endpoint does not have incidence at least two. Each degree-four H
vertex has at least two free neighbors by the general inequality, and
at most two since it must have two H neighbors to lie in a triangle.
Its U-degree is therefore exactly two.

Within each equal-degree block of H, labels may be permuted to put the
five-bit U-neighborhood masks in nondecreasing order. This is a complete
relabeling, since every finite list can be sorted and all other fixed
H edges depend only on ambient degrees. Unknown H edges are carried
along by the permutation; none is fixed by this ordering. The CNF
forbids exactly the inversions in adjacent members of such a block.
There are no additional symmetry restrictions.

The pure builder t12_C5_family_cnf.py uses the unchanged exact cardinality
helper t9_W289_cnf.py. Three finite searches produced proof traces.
Replay regenerates all three CNFs byte-for-byte, freshly compiles the
standalone exact RUP checker, verifies every added clause by reverse unit
propagation, and requires a verified empty clause. Only the complete
RUP checks establish the three graph exclusions.

Together the complete free-part cover,2614 exact Farkas contradictions,
and three complete RUP refutations exclude all five stated profiles.
The packing bound is counted only after the inclusive graph census and
outward-rounded maximum over all seventeen packing branches.
