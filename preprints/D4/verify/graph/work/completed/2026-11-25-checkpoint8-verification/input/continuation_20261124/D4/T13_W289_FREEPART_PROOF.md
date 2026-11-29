# Closing the E61,W289,T13 three-anchor profile

Assume22 vertices,61 edges, independence number at most five, exactly13
triangles, and degree multiset7^3,6^12,5,4^6. The sixth certified table
has q(17,4)=11, q(16,4)=9, q(13,3)=11 and q(14,3)=14.

## The free set is nonempty

Let U contain the vertices in no triangle, and H the remaining vertices.
Suppose U were empty. For every degree-four vertex v, the general
free-neighbor inequality would give t(v)>=4-13+q(17,4)=2.
Its closed-neighborhood complement gives t(v)<=13-11=2. Thus t(v)=2,
and the only triangles meeting N[v] are these two triangles through v.
All four neighbors of v are triangle-bearing. The two corresponding
edges in N(v) must therefore cover all four neighbors, so they form a
matching. Each neighbor lies in exactly one of the two triangles and in
no other triangle, hence has triangle incidence one. No two degree-four
vertices can consequently be adjacent, since both have incidence two.
The six degree-four vertices would be independent, a contradiction.

## Complete nonempty free-part cover

Only degrees four and five can be free. Their H-neighborhood weighted
incidence budgets are respectively13-q(17,4)=2 and13-q(16,4)=4.
There is at most one free degree-five vertex and at most six free
degree-four vertices, so1<=|U|<=7 and |H|>=15. An independent five-set
in U would cover H with incidence at most20 rather than39, so
alpha(U)<=4. The graph contains no K5: its ten triangles plus the three
other triangles could cover at most14 triangle-bearing vertices.

Replay takes every certified triangle-free alpha-four graph of orders
one through seven, and assigns ambient degree four to every vertex,
optionally selecting one vertex of ambient degree five. All854 allowed
degree assignments are tested. The H-degrees must be nonnegative and
at most two or four respectively;664 assignments fail this test.

For every independent subset I of U, the complete H-neighborhood union
interval is tested using the necessary inequality

    ceil(y/min(3,r)) + q(|H|-y,5-|I|) <= 13,

where r counts the positive H-degrees in I, and the first term is zero
if r=0. For |I|=4 the complement is a clique of order at most four by
the no-K5 result. Another183 assignments are excluded. Exactly seven
cases remain: the five-cycle with all ambient degrees four; the same
cycle with one degree-five vertex in each of its five possible positions;
and one six-vertex case.

## A direct contradiction for the six five-cycle cases

In a five-cycle case, |H|=17. Every free degree-four vertex u has exactly
two H neighbors. They are triangle-bearing and their total incidence
is at most two, so both have incidence exactly one. The two neighbors
are independent, hence lie in two distinct triangles. Call this pair
of triangles B(u).

For two nonadjacent free degree-four vertices u,v, their H-neighborhoods
are disjoint. Otherwise their union would have at most three vertices,
leaving at least14 common nonneighbors in H of independence number at
most three, requiring at least q(14,3)=14 triangles instead of13.
Their union therefore has four vertices. Its complement has13 vertices
of independence number at most three and at least11 triangles. At most
two triangles can meet the union. Since both B(u) and B(v) have size two,
this forces B(u)=B(v).

Adjacent free vertices also have disjoint H-neighborhoods: a common H
neighbor would form a triangle with their edge. Thus all H-neighborhoods
of the free degree-four vertices are pairwise disjoint.

The graph of nonadjacent pairs among the degree-four cycle vertices is
connected. With five such vertices it is the complementary five-cycle;
with four it is a four-vertex path. Replay checks this connectivity in
all six actual labeled cases. Equality B(u)=B(v) propagates along this
connected graph, so all at least four degree-four vertices share the
same two triangles. Either shared triangle would have to contain a
different H neighbor for each of those vertices. It would have at least
four vertices, impossible. This excludes all six five-cycle cases.

## The last six-vertex case

The last free graph has edges03,04,14,15,25,35, ambient degrees
4,4,5,4,4,4 and H-degrees2,2,4,2,2,1. Its remaining ambient degrees
are7^3,6^12,4. The same necessary type(P,d,t) system used in the
preceding graph proofs has168 variables and82 inequality rows here.
The full independent-union ranges are included. The supplied positive
integer Farkas vector has15 nonzero coefficients. Exact reconstruction
checks yA>=0 and yb=-10, excluding this case.

The catalog, all854 assignments, the six connectivity checks, and the
last exact integer contradiction give a complete exclusion of the
profile. Earlier bounded SAT searches in the two cycle representatives
were interrupted without conclusion. They are not used by this proof.
