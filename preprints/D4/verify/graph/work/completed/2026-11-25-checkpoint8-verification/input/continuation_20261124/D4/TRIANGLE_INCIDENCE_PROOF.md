# A new exact triangle bound at the D4 active graph frontier

Let G be the marked graph on22 near vertices. Assume alpha(G)<=5,
E(G)=61, and every induced21-vertex subgraph has at least54 edges.
The last assumption is the already proved geometric hereditary floor.
Then **T(G)>=8**.

The exact triangle-induction inputs used here are freshly recomputed:

* on21 vertices with alpha<=5 and54,55,56,57 edges, at least5 triangles;
* on20 vertices with alpha<=5 and47 through51 edges, at least4 triangles;
* on n=14,15,16,17,18 vertices with alpha<=4, at least2,3,4,6,8
  triangles respectively, minimized over every edge count;
* on22 vertices with alpha<=5 and61 edges, the earlier induction gives6.

The proof is consequently reduced to excluding T=6 and T=7. Write t(v)
for the number of triangles through v and U for the triangle-free vertices.
The hereditary floor gives d(v)<=7. If d(v)<=3, the graph outside its
closed neighborhood contains18 vertices with independence at most4 and
at least8 triangles, contradicting T<=7. Thus4<=d(v)<=7. Deleting one
vertex gives t(v)<=T-5. Also t(v)=0 implies d(v)<=5, since its neighborhood
is independent. If t(v)=1 then d(v)<=6, since a7-vertex neighborhood with
one edge contains an independent6-set.

## General triangle-free-neighbor inequality

Suppose a lower bound L holds for the number of triangles outside N[v].
At most2t(v) neighbors lie in a triangle containing v. Every other
neighbor which is not in U belongs to a triangle not containing v.
Distinct such neighbors cannot belong to the same triangle: its edge
between those neighbors would produce a triangle through v, contrary to
their definition. Therefore they hit distinct triangles among the at
most T-t(v)-L nonincident triangles removed by N[v]. Consequently

    |N(v) intersect U| >= max(0, d(v)-T-t(v)+L).

This argument remains valid when some triangles share vertices. The
implementation checks the inequality using actual complement triangle
counts for every vertex of all33,864 labelled graphs on3 through6 vertices.

## Excluding T=6

All t(v)<=1, so the six triangles are vertex-disjoint and |U|=4.
A triangle vertex cannot have degree4: outside N[v] would have17 vertices
and at least6 triangles, but at most5 remain after its own triangle is
removed. Thus it has degree5 or6. In the general inequality L is4 or3,
respectively, and each of the18 triangle vertices has at least2 neighbors
in U. This requires at least36 incidences with U. But every vertex of U
has degree at most5, giving at most20 incidences, a contradiction.

## Excluding T=7: the vertices in two triangles

All t(v)<=2. A vertex with t(v)=2 has degree at least5, since degree4
would leave a17-vertex, alpha<=4 graph with at least6 triangles, although
at most5 triangles remain. Let H be the vertices with t(v)=2, and h=|H|.
If two vertices of H were nonadjacent, deleting them would leave20
vertices, between47 and51 edges, and exactly3 triangles. The exact
induction requires at least4. Thus H is a clique. A K4 would give three
triangles through each of its vertices, so h<=3.

The triangle-incidence sum is21. There are21-2h vertices in one triangle
and1+h vertices in U. A vertex in one triangle has degree4,5 or6. The
general inequality gives at least2,1 or1 neighbors in U respectively,
using L=6,4 or3. In particular it has at least1. Hence

    21-2h <= sum_{u in U} d(u) <= 5(1+h).

This is impossible for h=0,1,2, so H is a triangle of three vertices,
each in exactly one additional triangle. All other vertices lie in
at most one triangle. There are exactly two types for those extra
anchor incidences, treated next.

### Three separate additional anchor triangles

Each of the three anchors belongs to a different additional triangle,
with two outside vertices. Put S_i=N(h_i) minus H, of size d_i-2.
The S_i are pairwise disjoint: an overlap would give another triangle
on two anchors. Each S_i induces exactly one edge, namely the edge of
the additional triangle through h_i. Its endpoints already lie in a
triangle and cannot belong to any triangle outside H. The other vertices
of S_i are independent.

There are four triangles meeting H, so the remaining three triangles
are vertex-disjoint and require nine vertices. The number of vertices
outside H and all S_i is 25-(d_1+d_2+d_3).

The graph outside N[h_i] has21-d_i vertices and independence at most4.
For d_i=5 it has at least4 triangles, impossible because only three
outside triangles are available. Thus d_i is6 or7, and its triangle
lower bound is9-d_i. At most d_i-6 outside triangles meet S_i. Each such
triangle uses at most one vertex of S_i, because eligible S_i vertices
are independent. The total available triangle vertices are at most

    25-sum(d_i) + sum(d_i-6) = 7 < 9,

a contradiction.

### An additional triangle on two anchors

Two anchors h_1,h_2 share an additional triangle h_1h_2x; the third
anchor h_3 has its own additional triangle. In N(h_1), the two edges
are h_2h_3 and h_2x. These share a vertex, so this neighborhood has an
independent set of size d_1-1. Therefore d_1<=6, and likewise d_2<=6.
All three anchor degrees remain at least5, with d_3<=7.

The outside sets S_1,S_2 intersect exactly at x and their remaining
vertices are independent. S_3 is disjoint and induces the single edge
from the third anchor triangle. The vertex x and those two edge endpoints
already belong to anchor triangles; no outside triangle can use them.
The number of vertices outside H and the union of the S_i is
26-(d_1+d_2+d_3).

There are three triangles meeting H, so four vertex-disjoint outside
triangles require twelve vertices. The graph outside N[h_i] has at least
9-d_i triangles, for every permitted degree5,6,7. At most d_i-5 of the
four outside triangles can meet S_i. Each uses at most one eligible
vertex of S_i, because those eligible vertices are independent. Thus
at most

    26-sum(d_i) + sum(d_i-5) = 11 < 12

vertices are available, again a contradiction. The two cases exhaust
the three extra incidences after the triangle H. This proves T>=8.

## Use in the complete packing proof

This lemma strengthens the inclusive61-edge portion of the existing
22-near census. No residual coefficient or other geometric assumption
changes. Every edge/wedge context and degree profile in the original
inclusive threshold is re-enumerated, all old exclusions remain valid,
and the new minimum payment is fed through all17 packing branches and
all26 M=27 near-count cases. Only that final maximum can be promoted.
