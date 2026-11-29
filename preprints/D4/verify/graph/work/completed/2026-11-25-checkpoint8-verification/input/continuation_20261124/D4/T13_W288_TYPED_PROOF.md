# Exact reduction of the remaining three-anchor T13 profile

## Scope and complete free-part cover

The graph has 22 vertices, 61 edges, 13 triangles, independence number at
most five, and degree profile 7^3, 6^11, 5^3, 4^5. The inherited induced
20-vertex edge floor is 48. All triangle floors are the frozen sixth
seed table, with digest
83085c80f236de8395b57de7f1fb2da148f4396c62d88f607f2586dc9a9b38b4.
Write U for the triangle-free vertices, H for all other vertices, and
 t(v) for the number of triangles containing v. Put
C(d)=13-q(21-d,4); at degrees 4,5,6,7 this is 2,4,6,9. At most C(d)
triangles meet the closed neighborhood of a degree-d vertex.

First U is nonempty. If U were empty, every degree-four vertex would
have t=2: the general free-neighbor inequality gives t>=2, and its
closed-neighborhood budget gives t<=2. All four neighbors would have
t=1, since its two neighborhood edges must cover all four bearing
neighbors and hence form a matching. The five degree-four vertices
would be independent and could not neighbor any degree-seven vertex
(which has t>=2). This would give an independent six-set.

Every free vertex has degree at most five, so 1<=|U|<=8. The H-neighbor
incidence budgets of a free degree-four or degree-five vertex are two
and four. Indeed its H-neighbors are independent, their incident triangle
sets are disjoint, and all those triangles meet its closed neighborhood.
If U contained an independent five-set, it would dominate H. Summing
its budgets would cover all 39 triangle incidences with at most 20,
a contradiction. Thus alpha(U)<=4. The graph contains no K5: the
per-vertex triangle-incidence caps at degrees 4,5,6,7 are respectively
2,4,5,4 (closed-neighborhood bounds for 4 and 5; vertex-deletion bounds
for 6 and 7). Each is smaller than the six triangles at a K5 vertex.

The exact triangle-free alpha-four graph catalog covers every possible
U up to relabeling; its 10,089 explicit augmentation maps are checked.
For each graph on one through eight vertices, all assignments of at
most five ambient fours and three ambient fives are tested. There are
15,789 assignments. Exactly 9,097 fail the necessary H-degree bounds
0<=k<=2 at a four and 0<=k<=4 at a five. The independent-set union test
rejects another 6,485, leaving 207 labeled cases.

For an independent I subset U, let y=|N_H(I)| and let r count vertices
of I with positive H-degree. Every one of those y bearing vertices
lies in a triangle meeting N_H(I). Since each individual N_H(u) is
independent, such a triangle contains at most min(3,r) of these vertices.
It therefore accounts for at most that many of the y vertices. The
remaining H\N_H(I) has independence number at most 5-|I|. The cover
checks all integer y in the full interval from max k(u) to min(|H|,sum k(u))
against

ceil(y/min(3,r)) + q(|H|-y,5-|I|) <= 13.

For r=0 the first term is zero. When |I|=4, the remaining vertices
must be a clique of size at most four because K5 is forbidden. No
numerical optimization prunes this cover.

## Vertex types and local compatibility

A type is (P,d,t), where P is the exact U-neighbor set, d the ambient
degree, and t>=1 the triangle incidence. The existing necessary type
constraints are reconstructed by catalog_type_constraints_v2.py. They
use exact vertex-deletion, closed-neighborhood, degree, and independent
set bounds. Their population variables are nonnegative and have exact
ambient degree multiplicities and total incidence 39.

There is an additional pointwise consequence of each free-vertex budget.
If u has k H-neighbors and budget B, every one of those neighbors has
incidence at least one, so a type containing u must have t<=B-k+1.

Two types (P,d,t) and (Q,e,s) cannot be adjacent when any of these
necessary conditions fails:

* P and Q are disjoint, since their common free neighbor would make a triangle.
* s<=C(d) and t<=C(e), since all triangles at one endpoint meet the other endpoint's closed neighborhood.
* If t=1, then s+(d-|P|)-2<=C(d). The corresponding condition holds with endpoints exchanged. This is the separately proved one-triangle neighbor lemma in TRIANGLE_ONE_NEIGHBOR_PROOF.md.
* If d=4, t=2 and P is empty, then s=1, and symmetrically at the other endpoint. Here all four neighbors bear triangles. The closed-neighborhood budget is exhausted by the two triangles at this vertex; their two neighborhood edges must be a matching. Every neighbor consequently lies in exactly one triangle.

These tests only forbid edges; passing them is not an existence claim.

For each free degree-five vertex u, N(u) is an independent five-set and
therefore dominates every vertex outside it. A bearing vertex with type
P not containing u and with P disjoint from N_U(u) must have an H-neighbor
whose type contains u and is compatible with its own type. If no such
possible type remains, its type is impossible and is deleted. Repeating
this deletion is sound by induction: every actual vertex type was
present initially, and an actual required neighbor cannot have vanished
at an earlier safe step.

The exact population LP also receives a supply inequality for each
neighbor-type support S that appears in this domination test. Count all
required vertices whose entire possible supporting set is contained in
S. Each needs at least one edge to S, while the vertices of each type
j in S supply at most (d_j-|P_j|)x_j edges. The corresponding inequality
has integer coefficients and is necessary even if the sets of actual
neighbors overlap.

The 170 saved scalar Farkas vectors verify nonnegative row multipliers,
nonnegative combined coefficients, and a strictly negative combined
right side. They leave exactly 37 cases. No floating-point status is
accepted as a proof of infeasibility.

## Necessary edge-flow system

A further exact relaxation introduces y_ij for the number of H-edges
between two surviving types, including y_ii for internal type edges.
There is no variable for an incompatible pair. Each type has degree flow

2y_ii + sum(j!=i)y_ij = (d_i-|P_i|)x_i.

For an actual graph, summing the triangle incidences of the H-neighbors
of a vertex gives at least 2t(v). If t(v)<=2, no triangle lies entirely
inside N(v), because it would create at least three triangles at v.
Every triangle meeting N[v] then contributes at most two neighbors,
so this sum is at most 2C(d). For t(v)>=3, each triangle through v
contributes two and every other triangle contributes at most three,
giving the bound 3C(d)-t(v). Multiplying these pointwise bounds by x_i
and replacing neighbor sums by the corresponding y_ij sums gives exact
linear inequalities.

Domination also requires, separately for each type i and free five u,
at least x_i edges from i to compatible types containing u whenever i
requires such neighbors. Finally y_ij<=n_e x_i and y_ij<=n_d x_j for
distinct types, where n_d is the total number of H vertices of degree d.
For internal type edges, 2y_ii<=(n_d-1)x_i. These are deliberately broad
capacity bounds and therefore cannot exclude an actual graph.

All coefficients are built as Python integers in t13_W288_edgeflow.py.
Exact Farkas certificates for this system are checked by integer sparse
accumulation. They are used only for the explicitly listed cases.

## Graph formulas and label coverage

Each retained graph case is mapped to a representative by an explicit
permutation of U preserving every edge and every ambient degree.
H is then labeled in the fixed order of its ambient degree classes.
The CNF forces the exact U graph, the exact ambient degrees, and no
triangle containing a U vertex. Two degree-seven vertices must be
adjacent: otherwise deleting them would leave only 47 edges on 20
vertices, below the inherited floor 48. This forces the three anchors
to form K3 and no other H-edge is fixed without a stated necessity.

Each H-triangle variable is equivalent to its three edges. Exactly
13 triangles are required, and every H vertex has the proved incidence
range. Sequential cardinality states are exact equivalences, using
the previously audited four-clause recurrence. An H vertex must choose
a surviving type of its ambient degree. The chosen type fixes every
U-edge and the exact triangle incidence. Adjacent H vertices must choose
compatible types. For each free u, Boolean variables for
(edge(u,v) AND t(v)>=k) encode the exact weighted H-neighbor incidence
sum, which is bounded by u's proved budget. Every six-vertex set has an
edge, enforcing alpha<=5.

Within each equal-degree H class, successive vertices have nondecreasing
type indices. This is a safe label choice: the graph's H vertices can
always be relabeled in that order, all other constraints being invariant
under such degree-preserving permutations. No order is imposed on the
unknown H-edge set itself.

A formula is excluded only after rebuilding it byte for byte and checking
the complete solver trace with the separately compiled exact RUP checker.
The solver itself and its timeout status have no proof authority. The
final replay receipt lists the complete case cover, all exact duals,
all representative maps, and all required successful RUP replays. Until
that receipt passes with no omitted cases, this document supports only
the explicit partial reductions and does not exclude the whole profile.

## Final division of the remaining representatives

The exact type and edge-flow certificates, followed by the explicit maps,
leave representatives 0,1,5,9,22,23,32,33. Representatives 0,1,5,9,32,33
are assigned to the frozen v2 formulas and complete standalone RUP replays.
Representative 22 is excluded by the connected-nonadjacency three-free-fours
argument in T13_W288_THREE_FOURS_PROOF.md. Representative 23 is excluded
by T13_W288_RESIDUAL_ONE_TRIANGLE_PROOF.md: a thirteen-vertex graph with
independence number at most three and at most eleven triangles has no vertex
in at most one triangle. Deleting the four bearing neighbors of its two
nonadjacent free fours leaves such a residual while preserving the original
incidence-one neighbors of the third free four.

The v3 and v4 formulas for representative 23, and their search traces, are
corroborative experiments. They are not dependencies of the complete rule.
The complete producer is t13_W288_typed_rule.py. Its PASS receipt requires
all 170 scalar Farkas certificates, all 12 edge-flow Farkas certificates,
all 37 typed relabeling maps, both analytic exclusions, and all six required
RUP replays, with hashes binding every source and proof input.
