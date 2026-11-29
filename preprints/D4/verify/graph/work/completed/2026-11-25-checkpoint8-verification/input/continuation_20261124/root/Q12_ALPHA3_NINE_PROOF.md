# A complete proof that q(12,3) is at least nine

The prior exact induction gives q(12,3)>=8 and q(11,3)>=6. Suppose a
twelve-vertex graph G with independence number at most three has exactly
eight triangles. Deleting a vertex gives triangle incidence t(v)<=2.
The sum of all twelve incidences is24, so every vertex has incidence
exactly two.

If d(v)<=3, its closed nonneighbors include eight vertices of independence
number at most two. They contain at least q(8,2)>=8 triangles. This leaves
no triangle meeting N[v], contradicting t(v)=2. Thus every degree is at
least four. The neighborhood of v has exactly two edges, so deleting one
endpoint from each leaves an independent set of size at least d(v)-2.
Hence d(v)<=5. All degrees are four or five.

Choose any vertex v. For degree four, its two neighborhood edges are
adjacent or disjoint; for degree five, they must be disjoint, since
adjacent edges leave an independent four-set. These are exactly three
anchor shapes. Their neighborhoods contain no triangles. The sum of
neighbor incidences is2d(v), and every triangle meeting N[v] contributes
at most two to that sum. Thus C(v)>=d(v), where C(v) counts triangles
meeting the closed neighborhood. The residual graph H=G-N[v] has order
seven or six and at most8-d(v) triangles. Its individual incidences are
at most two.

H has independence number at most two, so its complement is triangle-free.
It has no K4, since a vertex of K4 has at least three triangle incidences.
In particular the complement has independence number at most four, so the
previously completely verified alpha-four triangle-free catalog covers it.
For the two degree-four shapes only catalog graph70 of order seven
survives the triangle/incidence caps. For the degree-five shape the seven
graphs25 through31 of order six survive. These are nine complete cases.

Relabel N(v) and H independently; all28 or30 possible cross edges remain
unrestricted variables. Each necessary formula fixes the anchor and
residual graph, requires degrees four or five, incidence exactly two at
every vertex, exactly eight total triangles and an edge in every four-set.
Triangle conjunctions and cardinality recurrences are exact.

All nine formulas are rebuilt and each full RUP trace is checked by the
standalone integer checker. Initial unit conflicts require an explicit
checked empty clause. Every case is refuted, proving q(12,3)>=9. No graph
attaining nine is asserted. Packing-density consequences require separate
propagation through the full census and outward global reassembly.
