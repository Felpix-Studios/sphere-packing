# At least seven triangles on fifteen vertices with independence number at most four

This proof concerns unrestricted simple graphs. The previously certified
fifth seed table gives q(15,4)>=6, q(14,4)=4, q(10,3)>=4, q(11,3)>=6,
and q(12,3)>=8. Its digest is
ad69610afa7c0b773b95dbf261eb99ab5d6b4535b77c50c4188695bfb89f89c9.
Assume a graph G on fifteen vertices with alpha(G)<=4 has exactly six
triangles. Let t(v) count triangles through v, U be the triangle-free
vertices, and H the remaining vertices.

Deleting a vertex leaves fourteen vertices with at least four triangles,
so t(v)<=2. The total triangle incidence is eighteen; hence |H|>=9 and
|U|<=6. Every degree is at least three: a vertex of degree at most two
leaves at least twelve closed nonneighbors of independence number at most
three, forcing at least eight triangles.

## Complete cover when U is nonempty

A free vertex has an independent neighborhood, so its degree is three or
four. A free vertex of degree three leaves eleven closed nonneighbors
and all six triangles outside its closed neighborhood; every neighbor is
therefore free. A free vertex of degree four leaves ten closed
nonneighbors, forcing at least four triangles. The sum of triangle
incidences on its H-neighbors is at most two, because its neighborhood
is independent.

There is no independent four-set in U. Such a set would cover H with its
H-neighborhoods, giving total incidence at most eight, whereas H has
incidence eighteen. Thus alpha(U)<=3. Consequently the degree inside U
is between two and three; an ambient degree-three vertex has U-degree
three, and an ambient degree-four vertex has U-degree two or three.
The graph contains no K4: each vertex of a K4 lies in three triangles,
contradicting the already proved incidence bound t(v)<=2.

The previously frozen complete triangle-free catalog is replayed, including
all its explicit augmentation maps. We inspect every representative on
orders1..6, retain those with U-degrees in[2,3] and alpha<=3, and enumerate
every subset of its U-degree-three vertices as the possible ambient-degree-
three vertices. All other vertices have ambient degree four. This is a
complete graph/degree cover without a color-symmetry assumption.

For each nonempty independent set I in U of size a, let r count its
members with positive H-degree k_u. Put Y=union N_H(u), of size y. We
enumerate every integer y from max k_u to min(|H|,sum k_u). The necessary
triangle inequality is

    ceil(y/min(3,r)) + q(|H|-y,4-a) <= 6.

For r=0 the first term is zero. The first term counts distinct triangles
hit by Y: every vertex of Y is on a triangle, and a triangle contains at
most one neighbor of each free vertex, hence at most min(3,r) vertices
of Y. The graph H\Y has independence number at most4-a and its triangles
are disjoint from the first group. For a=3 it is a clique, and the no-K4
observation gives |H|-y<=3. Overlaps of neighborhoods are fully permitted
by the union-size enumeration.

Exactly four graph/degree cases remain, with all ambient degrees four:

* U4 is C4 (catalog ID6), each H-degree two;
* U5 is C5 (ID13), each H-degree two;
* U6 has degrees2^4,3^2 (ID33), with H-degrees2^4,1^2;
* U6 is C6 (ID34), each H-degree two.

All t(v) on H are one or two. Thus the number with incidence one is
exactly 2|H|-18. A free vertex with two H-neighbors must have both of
incidence one. In the U6 cases |H|=9, so there are no incidence-one
vertices, contradicting the presence of a free vertex with two H-neighbors.
In the U5 case there are only two incidence-one H-vertices. Each has at
most alpha(U)=2 U-neighbors, yielding capacity four for ten crossing edges.

For U4, there are four incidence-one H-vertices. The exact union inequality
allows only y=4 for each nonadjacent pair in C4, so the two H-neighborhoods
of any such pair are disjoint. An H-vertex's U-neighborhood is independent;
it cannot contain a nonadjacent pair and therefore has at most one vertex.
This yields capacity four for eight crossing edges. All nonempty-U cases
are excluded by these integer contradictions.

## Complete triangle-intersection cover when U is empty

If U is empty, every vertex is in one or two triangles. Eighteen
incidences on fifteen vertices force exactly three vertices in two
triangles and twelve in one. Label the six distinct triangles0..5.
Each of the three doubly incident vertices corresponds to an unordered
pair of distinct triangle labels, with repetitions allowed if two
triangles share an edge. Thus their intersection pattern is a multiset
of three pairs from the fifteen possible pairs of six labels.
All C(17,3)=680 such multisets are enumerated.

For each multiset, the cover enumerates all720 permutations of the six
triangle labels and selects the lexicographically least relabeled
multiset. This is exhaustive finite relabeling, not a graph-isomorphism
oracle. There are eight distinct canonical multisets. To realize one,
make one shared vertex for each pair occurrence and add private vertices
to fill each triangle to size three. The result has fifteen vertices.
Directly enumerate every triangle in the graph of these prescribed
triangle edges. Two canonical multisets are impossible: they either
describe repeated rather than distinct triangles, or the prescribed
edges already create an additional triangle. Six patterns remain:

    01,01,02; 01,01,23; 01,02,03;
    01,02,13; 01,02,34; 01,23,45.

Any hypothetical G with U empty appears in this cover: label its six
triangles, record its three shared vertices, permute the triangle labels
as above, and then relabel shared and private vertices to the constructed
pattern. Additional edges are left as unrestricted CNF variables. No
extra graph automorphism restriction is imposed.

## Necessary CNFs and complete integer RUP refutations

For each of the six patterns, q15_seven_triangle_cnf.py fixes all the
prescribed triangle edges. Every other edge is a Boolean variable. A
clause forbids every triangle not among the six prescribed triples.
Each five-set is required to contain an edge, encoding alpha(G)<=4.

The degree restrictions are also proved necessary. A vertex with incidence
t has at most4+t neighbors, since its neighborhood has t edges and
independence number at least d-t. Therefore every degree is at most six,
and an incidence-one vertex has degree at most five. A degree-three vertex
would leave all six triangles outside its closed neighborhood and hence
would be free, impossible when U is empty. At degree four, the general
free-neighbor inequality gives

    0 >= 4-6-t(v)+q(10,3) = 2-t(v),

so an incidence-one vertex cannot have degree four. Accordingly the CNF
requires degree exactly five at incidence-one vertices and degree between
four and six at incidence-two vertices. These intervals are necessary
and impose no unproved degree parity or symmetry constraint.

Cardinality clauses use the frozen pure helper t9_W289_cnf.py. Its
sequential state s(i,j) is equivalent in both directions to having at
least j true inputs among the first i. The boundary constants and final
lower/upper state clauses enforce precisely the stated interval. Any
admissible graph extends to satisfying assignments of all these states.

Replay rebuilds all six CNFs byte-for-byte. Each supplied proof trace is
then checked by the standalone exact rup_check.cpp verifier. Every added
clause must follow by reverse unit propagation from previously proved
clauses, and a proved final empty clause is required. Deleted clauses are
retained, which is safe because they remain consequences of the original
formula. All six complete refutations pass. Solver outcomes alone are
not accepted; earlier generic SAT timeouts contribute no evidence.

Thus both U partitions have complete refutations. No fifteen-vertex
alpha<=4 graph has six triangles. Combining with the earlier q(15,4)>=6
proves q(15,4)>=7. Sharpness is not established by this proof. The seed
can lower the packing ceiling only after exact induction, complete graph
census, and outward-rounded global branch assembly.
