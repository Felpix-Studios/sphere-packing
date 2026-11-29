# Three free fours with connected nonadjacency

This lemma concerns the current 22-vertex, 13-triangle, independence-at-most-five
case, with free part U a five-cycle. A free vertex means one contained in no
triangle. Assume three vertices of U have ambient degree four and that their
induced **nonadjacency** graph is connected. Each has two neighbors in H and
the closed-neighborhood triangle budget two, from q(17,4)>=11. Those two
neighbors are independent, each lies in exactly one triangle, and the two
triangles are distinct. Denote the resulting two-element triangle set by C(u).

For nonadjacent degree-four vertices u,v of U, their H-neighbor union has
size at most four. It cannot have size at most three: its complement in H
would have at least fourteen vertices, independence number at most three,
and thus at least fourteen triangles by q(14,3)>=14. Therefore the union has size four,
its complement K has thirteen vertices and independence number at most three,
and K has at least eleven triangles by q(13,3)>=11. At most two of the thirteen total
triangles can meet that union. The sets C(u) and C(v) both have size two,
so C(u)=C(v). Connectivity implies all three selected degree-four vertices
have the same two-element triangle set.

Their three H-neighbor pairs are pairwise disjoint. A nonadjacent pair was
just shown to have union size four. An adjacent pair cannot have a common
H neighbor, because that would form a triangle through U. Consequently six
distinct vertices, each of triangle incidence exactly one, fill the same two
triangles. Each triangle contains exactly one vertex from each of the three
pairs.

Choose a nonadjacent pair u,v among the three free vertices, and let w be the
third. Delete N_H(u) union N_H(v) from H. The remaining graph K has thirteen
vertices, independence number at most three, and exactly eleven triangles.
The two vertices of N_H(w) remain, and their unique triangles were both
destroyed. Thus K has a free vertex x. Its neighborhood is independent, so
its degree in K is at most three. At least nine vertices of K lie outside
N_K[x], and that induced graph has independence number at most two. It has
at least twelve triangles by q(9,2)>=12, contradicting the eleven triangles in K.

The connectivity assumption is essential to this argument. It holds for
representative 22, whose free degree-four vertices are 2,3,4 and whose
nonadjacency edges are 2--3 and 3--4. It does not hold for representative 23.
This proof makes no claim about that representative or about a pair of free
degree-four vertices on its own.
