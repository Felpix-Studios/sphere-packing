# A stronger auxiliary triangle seed: q(14,4) >= 3

Here q(n,a) denotes the minimum number of triangles in a simple graph on n
vertices with independence number at most a. This lemma is a proved lower
bound, not a sharpness claim. It uses the already proved q(10,3)>=4, and the
earlier exact-induction facts q(9,3)>=1, q(6,2)>=2, q(14,4)>=2.

Suppose a graph G on14 vertices with alpha(G)<=4 has exactly two triangles.
The previous bound already excludes fewer than two. Let H contain all
triangle-bearing vertices and let U be the other vertices.

Every vertex has degree at least four. Indeed, a degree at most three leaves
at least ten vertices outside the closed neighborhood, with independence
number at most three, requiring at least four triangles. Every U vertex has
an independent neighborhood and hence degree at most four, so degree exactly
four. Its closed-neighborhood complement has nine vertices and independence
number at most three, and therefore contains at least one triangle. Thus
N(u) meets at most one of G's two triangles. Since N(u) is independent, at
most one of its vertices can lie in that triangle. Consequently every U
vertex has at most one H neighbor.

Also no U vertex can neighbor a vertex common to both triangles: both
triangles would then meet its closed neighborhood, leaving no triangle
outside it. This observation excludes both overlapping cases:

* If the triangles share an edge, H has four vertices. A vertex common to
  both triangles has no U neighbor and degree at most three, a contradiction.
* If they share just one vertex v, H has five vertices. The common vertex v
  has no U neighbor and has all four other H vertices as neighbors. The nine
  vertices U are therefore outside its closed neighborhood, are triangle-free,
  and have independence number at most three, contradicting q(9,3)>=1.

It remains to consider two vertex-disjoint triangles, say A and B, each on
three vertices. Now |H|=6 and |U|=8. Edges from A to B form a matching: two
such edges sharing an endpoint, together with an edge of the opposite
triangle, would create a third triangle. Write k<=3 for its size. Let r(v)
be the number of U neighbors of a vertex v in H. The H-neighbor bound for U
gives sum_{v in H} r(v)<=8. Minimum degree four gives r(v)>=2 if v is
unmatched and r(v)>=1 if v is matched. Hence

    12-2k <= sum r(v) <= 8,

so k is two or three.

For any nonadjacent pair a in A, b in B, the U-neighbor sets of a and b are
disjoint, because every U vertex has at most one H neighbor. There are
exactly 8-r(a)-r(b) vertices of U nonadjacent to both. This induced graph is
triangle-free and has independence number at most two; an independent triple
would extend a,b to an independent five-set. Such a triangle-free graph has
at most five vertices, by q(6,2)>=2. Thus every nonadjacent cross pair obeys

    r(a)+r(b) >= 3.

If k=2, the preceding sum bounds force the r-values to be 1,1,2 on each
triangle, with ones at the matched vertices. Two matched vertices from
opposite triangles belonging to different matching edges form a nonadjacent
pair with r-sum2, a contradiction.

If k=3, all six r-values are at least one and sum to at most eight. At least
four of them equal one. A set of four vertices in the two triangles contains
a nonadjacent cross pair: every cross vertex has only its matching partner
as a neighbor, so a cross-complete set meeting both triangles has size at
most two unless one side is empty, in which case its size is at most three.
Again a nonadjacent pair has r-sum2, a contradiction.

This excludes every possible intersection pattern of the two triangles and
proves q(14,4)>=3. The accompanying audit independently enumerates all512
cross-edge subsets and every feasible integer attachment vector in the
disjoint case, then propagates the seed through the exact two-support
triangle induction. No SAT result or floating-point optimization is used.
