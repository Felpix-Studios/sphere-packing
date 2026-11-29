# Excluding ten triangles at E=61 under the inherited degree cap

Let G have 22 vertices, 61 edges, independence number at most five, and
maximum degree at most seven. In the packing application the last
condition follows from the proved hereditary floor of 54 edges on every
21-vertex induced subgraph. Then G cannot have exactly ten triangles.
This lemma is not an unrestricted q(22,5)>=11 claim: the degree cap and
edge count are essential to its last counting step.

All triangle floors come from the frozen fifth seed table, digest
ad69610afa7c0b773b95dbf261eb99ab5d6b4535b77c50c4188695bfb89f89c9.
Write U for the triangle-free vertices and H for the others; t(v) is the
number of triangles through v. Assume T=10.

## Necessary free-part structure

Every degree is at least four, since q(18,4)>=12 excludes degree at most
three by the closed-neighborhood complement. A degree-four vertex has
seventeen closed nonneighbors with independence number at most four;
q(17,4)>=10 means all ten triangles lie outside its closed neighborhood.
It is consequently in U and all its neighbors are in U.

A vertex u in U has degree four or five. If its degree is five, the
sixteen vertices outside N[u] force at least eight triangles. Since N(u)
is independent, the sum of the triangle incidences on N_H(u) is at most
two. Degree-four free vertices have incidence budget zero. An independent
five-set in U would cover H with its H-neighborhoods, giving total triangle
incidence at most ten, whereas the total on H is thirty. Therefore
alpha(U)<=4. In particular U is triangle-free of order at most thirteen,
by q(14,4)>=4, and every U-neighborhood has at most four vertices.

The set U is nonempty. If it were empty, degree four was already excluded.
For degree five the general free-neighbor inequality would give t(v)>=3,
using q(16,4)>=8, while the closed-neighborhood complement gives t(v)<=2.
Thus every degree would be at least six, contradicting degree sum122.

Inside U, a degree-four vertex has U-degree four; a degree-five vertex has
U-degree three or four and H-degree two or one. Hence the U-graph has
minimum degree at least three, maximum degree at most four, and alpha<=4.
There is no K5 anywhere in G: its ten triangles would account for all
triangles, so H would consist exactly of its five vertices, whereas
|H|=22-|U|>=9.

## Exact complete graph and degree cover

alpha4_triangle_free_catalog.json contains an explicit isomorphism cover
of all triangle-free graphs of independence number at most four and
maximum degree at most five through order thirteen. The class is closed
under induced subgraphs. On adding a vertex its neighbor set must be
independent, have size at most five, avoid old vertices already of degree
five, and meet every independent four-set of the preceding graph. These
conditions are exactly what preserves the three stated properties.
The pure verifier checks every one of these extensions, and the supplied
permutation preserves all edges and nonedges of the child representative.
All 10,089 augmentation maps are checked; no canonical-labeling library
or numerical solver is used by replay. In a triangle-free graph of
alpha<=4 the maximum degree is automatically at most four, but the
slightly looser catalog degree cap is harmless.

The representative counts from order zero through thirteen are
1,1,2,3,7,13,32,71,179,290,313,105,12,1. For every graph of orders1..13
with minimum degree at least three, the cover enumerates every subset of
its U-degree-four vertices as the possible ambient-degree-four vertices.
All other vertices have ambient degree five. This gives the exact
H-degree k_u of every u, without a color-symmetry assumption.

For every nonempty independent subset I of U of size a, let r count its
members with positive k_u, and Y=union N_H(u), with size y. Its possible
sizes range from max k_u to min(|H|,sum k_u). Each vertex of Y is on a
triangle; each triangle contains at most min(3,r) vertices of Y. Hence at
least ceil(y/min(3,r)) triangles hit Y. The complement H\Y has independence
number at most 5-a. The necessary condition is consequently

    ceil(y/min(3,r)) + q(|H|-y,5-a) <= 10.

For r=0, use zero for the first term. If a=4 the complement is a clique,
and its order is at most four because G has no K5. The code enumerates
every integer y in the allowed interval and rejects only if none works.
Thus overlaps among the H-neighborhoods are fully allowed.

Exactly eight graph/degree cases survive these necessary tests. Every
vertex in them has ambient degree five:

* one cubic U on eight vertices (catalog ID178);
* four cubic U graphs on ten vertices (IDs268,281,299,312);
* two U graphs on eleven vertices, with U-degrees 3^10,4 (IDs33,61);
* one U graph on twelve vertices, with U-degrees 3^8,4^4 (ID0).

The small-U case is included: no independent four-set was assumed to exist.

## Excluding the eight-vertex case

Here |H|=14 and every u has two H-neighbors, each of triangle incidence
one. For every independent triple I in U, the exact union inequality
above allows only y=6; thus the three two-element neighborhoods are
pairwise disjoint. Direct finite inspection of this fixed graph checks
all sixteen nonadjacent pairs and all eight independent triples: every
nonadjacent pair extends to one of those triples.

An H-vertex's U-neighborhood is independent, since a triangle meeting U is
impossible. It therefore cannot contain two U-vertices: their nonadjacent
pair extends to an independent triple and would violate disjointness.
The sixteen U-H edges would need sixteen distinct H endpoints, but H has
only fourteen vertices. Contradiction.

## Triangle incidence caps on H

The vertices of H have ambient degrees five, six, or seven. Deleting one
leaves 21 vertices with 56,55,54 edges respectively. The exact triangle
floors at these edge counts are 6,7,7. Thus t(v)<=4 at degree five and
t(v)<=3 at degree six or seven. A vertex with t(v)=1 has a neighborhood
with exactly one edge, hence an independent set of size d(v)-1; since
alpha(G)<=5, its degree is at most six. Conversely t(v)=4 forces degree
five. Each H-vertex has at most four U-neighbors, because its U-neighborhood
is independent and alpha(U)<=4.

If u has two H-neighbors, both must have triangle incidence one: each has
positive incidence and their sum is at most two. Let m be the number of
vertices of H with triangle incidence one.

For U11, ten vertices have two H-neighbors, giving twenty such edges.
Therefore m>=5. But H has eleven vertices, with total incidence at most
m+4(11-m)<=29, whereas it must be thirty. For U12, eight vertices have
two H-neighbors; sixteen edges force m>=4 in H10. Its incidence is at
most m+4(10-m)<=28, again a contradiction.

For U10, twenty edges force m>=5 in H12. Incidence thirty and the cap four
force m<=6. Among the remaining 12-m vertices, at least 2m-6 must have
incidence four, because all others have incidence at most three. These
vertices have degree five. The m incidence-one vertices have degree at
most six; all remaining degrees are at most seven. Hence the ambient
degree sum on H is at most

    6m + 5(2m-6) + 7(12-m-(2m-6)) = 96-5m <= 71.

Its actual sum is 2E-5|U|=122-50=72. Contradiction. This argument covers
all four cubic representatives simultaneously. All eight cases are
excluded, completing the conditional E61,T10 proof.

Only the subsequent complete inclusive census and outward-rounded
seventeen-branch assembly constitute a certified density improvement.
