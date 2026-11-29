# A complete proof that q(13,3) is at least fourteen

As in the previous proofs, q(n,a) is the minimum triangle count in a
simple graph with n vertices and independence number at most a. The
complete proof of q(13,3) >= 13 is already available. Suppose G attains
thirteen triangles; this note gives a complete finite refutation.

Use d(v), t(v), C(v) for degree, triangle incidence, and the number of
triangles meeting N[v], respectively. The proved inputs are q(9,2)=13,
q(10,2)>=20, q(8,2)>=8 and q(12,3)>=8.

## Minimum degree four and positive triangle incidences

A vertex of degree at most two leaves at least ten closed nonneighbors
with independence number at most two. These already contain at least
twenty triangles, a contradiction. Thus the minimum degree is at least
three. If d(v)=3, the nine vertices H outside N[v] contain at least
thirteen triangles. All triangles of G therefore lie in H, and v and
its three neighbors all have triangle incidence zero. Every vertex with
zero triangle incidence has an independent neighborhood, so its degree
is at most three and hence exactly three.

The three vertices N(v) form an independent set. Each has only two
neighbors other than v, so there are at most six edges from N(v) to the
nine vertices H. An independent three-set must dominate every vertex
outside itself when alpha(G)<=3. In particular N(v) must dominate all
nine vertices of H, which needs at least nine such edges. This is
impossible. Thus every degree is at least four, and every triangle
incidence is positive. Deleting any vertex and using q(12,3)>=8 gives
t(v)<=5. Deleting one endpoint from each of the t(v) neighborhood edges
gives d(v)-t(v)<=3, and therefore d(v)<=8.

The sum of incidences is 39. Either some vertex has incidence one or two,
or all thirteen vertices have incidence three. These cases are exhaustive.

## Low-incidence anchors

If t(v) is one or two, d(v)>=4 and d(v)-t(v)<=3 give exactly the same four
neighborhood shapes as in the proof excluding twelve triangles:

1. d=4, t=1: a single edge on four neighbors.
2. d=4, t=2: two adjacent edges on four neighbors.
3. d=4, t=2: two disjoint edges on four neighbors.
4. d=5, t=2: two disjoint edges and one isolated neighbor.

For shape 1 the one-triangle neighbor lemma gives C(v)>=3, since all four
neighbors bear triangles. For shapes 2 and 3, C(v)>=2. For shape 4, the
five positive neighbor incidences sum to at least five; no triangle lies
wholly in its two-edge neighborhood, so this sum is at most 2C(v), giving
C(v)>=3. The corresponding upper bounds on triangles of H=G-N[v] are
10, 11, 11 and 10. The global degree/incidence intervals used in these
formulas are [4,8] and [1,5].

## Uniform-incidence anchors

Now suppose all vertices have incidence three. A degree-four vertex has
eight closed nonneighbors containing at least eight triangles, so C(v)<=5.
The sum of neighbor incidences is 12. Each triangle meeting N[v] contributes
at most two to that sum unless it lies wholly in N(v), in which case it
contributes three. The four-vertex neighborhood has exactly three edges,
so contains at most one triangle. Therefore

    12 <= 2 C(v) + triangles(N(v)) <= 11,

a contradiction. All degrees are consequently five or six, using
d(v)-t(v)<=3 again.

If there is a degree-five vertex, its five neighbors have exactly three
edges and independence number at most three. Up to isomorphism there are
exactly three such graphs: K3 with two isolated vertices, a three-vertex
path together with an edge, or a four-vertex path with one isolated vertex.
The excluded fourth three-edge shape is a three-leaf star with an isolated
vertex, whose four leaves/isolated vertices are independent. The formal
verification enumerates every labeled three-edge neighborhood and checks
this cover explicitly.

The sum of the five neighbor incidences is 15. The K3 shape has one
neighborhood triangle, so 15<=2C(v)+1, giving C(v)>=7 and at most six
triangles in H. The two path shapes have no neighborhood triangle, so
15<=2C(v), giving C(v)>=8 and at most five triangles in H.

If there is no degree-five vertex, all degrees are six. A six-vertex
neighborhood with three edges and independence number at most three must
consist of three disjoint edges: if any two edges share a vertex, two
vertices cover all three edges and the four others are independent.
The six neighbor incidences sum to 18, with no neighborhood triangle, so
C(v)>=9 and H has at most four triangles. This last formula requires all
degrees to be six and all incidences to be three.

## Complete catalog cover and refutations

For every anchor, H has independence number at most two. Its complement
is triangle-free and has independence number at most four, since G has no
K5: such a clique would force incidence at least six at each of its
vertices. The verified triangle-free alpha-four catalog covers H at orders
eight, seven or six. Filter it only by the stated triangle cap and the
relevant maximum individual incidence (five or three). Across all eight
anchor types, exactly 134 cases survive this necessary filtering.

Each case labels the anchor, its neighborhood and its closed nonneighbors
independently. All edges between the last two sets remain unrestricted
variables. The formula imposes only the proved degree/incidence ranges,
the exact anchor, thirteen total triangles, and an edge in every four-set.
Triangle conjunctions and cardinality recurrences are exact. Every saved
formula is rebuilt byte for byte and its entire RUP proof is checked with
the independently audited standalone integer checker. Initial unit
conflicts are checked using an explicit empty-clause proof.

All 134 cases are refuted. Together with the prior lower bound this proves
q(13,3)>=14. Sharpness is not asserted. Any packing-density consequence
still requires the complete graph census and outward-rounded all-branch
reassembly.
