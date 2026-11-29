# A thirteen-vertex residual cannot have a vertex in at most one triangle

## General lemma

Let K be a simple graph on thirteen vertices with independence number at most
three and at most eleven triangles. Use only the proved triangle lower bounds
q(8,2)>=8, q(9,2)>=12, and q(12,3)>=8.

Every vertex of K has degree at least four. Otherwise its closed nonneighbors
would contain at least nine vertices with independence number at most two and
therefore at least twelve triangles. In particular no vertex can be free:
the neighbors of a free vertex form an independent set of size at least four.

Suppose t(v)=1. Its neighborhood has just one edge. A set of at least five
vertices with just one edge has an independent four-set, so d(v)<=4. Hence
d(v)=4. Its eight closed nonneighbors have independence number at most two,
so at most 11-8=3 triangles meet its closed neighborhood. All neighbors bear
triangles, because K has no free vertices. The general one-triangle neighbor
lemma from TRIANGLE_ONE_NEIGHBOR_PROOF.md gives, for every neighbor w,

    t(w) + 4 - 2 <= 3.

Thus t(w)=1, and the same argument gives d(w)=4.

Let A be the set of all vertices of triangle incidence one. It has no edges
to its complement, every vertex has degree four in A, and its unique triangles
partition A. Therefore m=|A| is a positive multiple of three at most thirteen:
m is 3, 6, 9, or 12.

* m=3 cannot support degree four.
* If m=6, take v in A. Each of its four neighbors has degree four in A and
  at most one neighbor outside N_A[v]. After removing its edge to v it
  therefore has at least two neighbors inside N_A(v). The four neighbors
  span at least four edges, giving t(v)>=4 rather than one.
* If m=9, A has exactly three triangles. The bound q(9,2)>=12 forces
  alpha(A)>=3. Its nonempty complement has no edge to A, so K has an
  independent set of size at least four.
* If m=12, A has exactly four triangles, contradicting q(12,3)>=8 since
  alpha(A)<=3.

Every case is impossible. Every vertex of K therefore belongs to at least
two triangles. This lemma does not assert that K itself is impossible.

## Application to representative 23

The free part U is the five-cycle with edges
{02,03,13,14,24}, and its free degree-four vertices are 1,3,4.
Each has two bearing neighbors, each lying in exactly one triangle, because
its closed-neighborhood triangle budget is two from q(17,4)>=11.

The nonadjacent free vertices 3 and 4 have disjoint H-neighbor pairs. If
their union had size at most three, at least fourteen vertices of H would
be nonadjacent to both 3 and 4, giving independence number at most three
and at least fourteen triangles by q(14,3)>=14. Their union consequently
has size four. Deleting it from H leaves a thirteen-vertex graph K with
independence number at most three. The two neighbors of vertex 3 lie in
two distinct triangles (they are nonadjacent), so at least two triangles
are deleted. Thus K has at most eleven triangles.

Vertex 1 is adjacent to both 3 and 4 in U. Each of its H neighbors is
therefore distinct from every H neighbor of 3 and 4, since a common neighbor
would make a triangle through a free vertex. Both H neighbors of vertex 1
remain in K. Their original triangle incidence was one, so their incidence
in K is at most one, contradicting the general lemma.

No SAT status or timeout is used by this argument.
