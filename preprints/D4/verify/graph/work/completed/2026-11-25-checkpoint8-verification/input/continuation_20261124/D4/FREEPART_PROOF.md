# Exact free-part cover and Boolean proof

This auxiliary proof concerns the marked graph in the D4 22-near branch.
It supplements the already banked triangle-incidence theorem. Its input
is a degree profile on 22 vertices, 61 edges, exactly eight triangles,
independence number at most five, and inherited edge floors F(20)=48 and
F(21)=54. The profiles handled here have one or two degree-three vertices
and at most seven vertices of degree at most five. The proof does not
assume that a surviving abstract graph can be geometrically realized.

## Triangle-free and triangle-bearing vertices

Let U be the vertices lying in no triangle and H its complement. Every
vertex in U has degree at most five, since its neighborhood is independent.
The vertices outside the closed neighborhood of any degree-three vertex
form an 18-vertex graph with independence number at most four. The exact
triangle induction gives at least eight triangles there. Thus all eight
triangles of the full graph avoid this closed neighborhood: every
degree-three vertex and all three of its neighbors belong to U. Write S
for all degree-three vertices. No vertex of S is adjacent to H.

Since |U| is at most seven, |H| is at least fifteen. Two nonadjacent
vertices of S would imply alpha(H)<=3, contrary to the exact unrestricted
floor of nine triangles on 13 vertices with independence number at most
three. Thus S is a clique. It is triangle-free, so it has size at most
two. When |S|=2 its two vertices are adjacent; their remaining two
neighbors each are four distinct vertices, since otherwise a triangle
would meet S. When |S|=1 its three neighbors are distinct and independent.

## Exhaustive enumeration of U

The script `freepart_cover.py` enumerates every possible size and degree
multiset of U, including all of S. Vertices not chosen for U belong to H.
The initial fixed edges are a three-leaf star for |S|=1, or two adjacent
vertices with two leaves each for |S|=2. The other vertices of U have no
edges to S. Every subset of the remaining possible U edges is enumerated,
except pairs within one anchor's neighborhood, which are already
forbidden by triangle-freeness.

The only label reductions sort ambient degrees within the three star
leaves, within each pair of double-star leaves, and within the remaining
vertices. In the double-star case the pairs can also be exchanged by
exchanging the two degree-three anchors. Every unlabeled configuration
has a labeling satisfying these orders; no restriction is placed on
the remaining edges after choosing that labeling. Duplicate cases are
harmless.

For a proposed U graph, every vertex's number of neighbors in H is its
ambient degree minus its degree in U. Negative values are impossible.
For any independent subset I of U, the vertices of H avoiding all its
neighbors have independence number at most 5-|I| and at most eight
triangles. The exact induction implies the following cardinality caps:

| Size of I | Maximum H nonneighbors |
|---:|---:|
| 1 | 18 |
| 2 | 12 |
| 3 | 8 |
| 4 | 4 |
| 5 | 0 |

For each I, the sum of its members' H degrees is an upper bound on the
size of the union of their H neighborhoods. If that sum is less than
|H| minus the tabulated cap, the case is impossible. A six-vertex
independent subset of U is impossible directly. These are integer
inequalities; no numerical LP filtering occurs. In particular a vertex
of U nonadjacent to an anchor must have at least |H|-12 neighbors in H.

At least one anchor is nonadjacent to every vertex of H, so alpha(H)<=4.
Its edge count is exactly 61-E(U)-E(U,H). The script also rejects a case
if the exact triangle table at this size, alpha=4 and edge count exceeds
eight. Every remaining case is passed to the Boolean encoding below.

## Necessary Boolean model

The CNF has one Boolean variable for every unfixed graph edge. It fixes
the enumerated U graph and all S-H nonedges. It fixes edges between any
two degree-seven vertices: otherwise deleting them would leave fewer
than F(20)=48 edges. Cardinality encodings require each vertex's exact
ambient degree. Every triangle meeting U is forbidden. Variables for
H triples are equivalent to the conjunction of their three edges, and
their sum is exactly eight.

Each H vertex is in at least one triangle, by definition of H, and at
least max(0,d-5) triangles because a d-vertex neighborhood with fewer
than d-5 edges has an independent six-set. Every H vertex is in at most
three triangles: deleting it leaves 21 vertices with 54 through 57 edges,
and each of these exact triangle table entries is at least five. Finally
every six-element vertex subset is required to contain an edge. Thus
every graph covered by a case would yield a satisfying assignment.

Auxiliary variables in the sequential cardinality encoding only express
these integer cardinality constraints. The original edge interpretation
and all graph clauses are also checked directly if a model is found.

## Independent proof check

The search solver's answer alone is not counted. For every excluded case,
its emitted clause proof is verified by `rup_check.cpp`, a separate exact
unit-propagation program with no SAT search or external solver library.
For each added clause C it temporarily assumes every literal of C false
and requires a unit-propagation contradiction from the original clauses
and already verified additions. This proves C by reverse unit propagation.
The proof must end in a verified empty clause. Deletion instructions are
ignored; retaining proved clauses only strengthens the formula used by
this sound inference. The checker is compiled with assertions enabled.

The case-cover receipt binds its source, this explanation, the induction
inputs, every CNF, every emitted proof, and the checker source. Only a
complete cover in which every remaining case has a checked empty clause
can exclude a degree profile. That profile-level result is then used by
the complete inclusive degree census, followed by outward reassembly of
all 17 D4 branches.
