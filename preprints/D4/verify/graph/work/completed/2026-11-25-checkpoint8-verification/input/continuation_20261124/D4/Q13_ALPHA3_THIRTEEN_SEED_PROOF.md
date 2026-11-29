# The seventh triangle seed: q(9,2)=13 and q(13,3)>=13

The sharp nine-vertex statement is proved in
../root/Q9_ALPHA2_SHARP_THIRTEEN_PROOF.md and independently audited in
q9_seed_independent_audit.json. Its witness is checked on all512 subsets.

The old sixth-seed table proves q(13,3)>=11 and q(12,3)>=8. The complete
fifteen-case proof in ../root/Q13_ALPHA3_TWELVE_PROOF.md excludes eleven
triangles; q13_seed_independent_audit.json independently rebuilds and replays
all fifteen formulas. Thus q(13,3)>=12.

To exclude twelve, suppose G has thirteen vertices, alpha(G)<=3 and twelve
triangles. The new nine-vertex floor gives minimum degree four: a smaller
degree leaves at least nine closed nonneighbors of independence number at
most two, hence at least thirteen triangles. There are no free vertices,
since a free vertex's at least four neighbors would be independent. Vertex
deletion and q(12,3)>=8 give t(v)<=4.

The total triangle incidence is36, so some vertex has t(v)<=2. Its
neighborhood spans t(v) edges. Removing one endpoint of each edge leaves
an independent set, so d(v)-t(v)<=3. With d(v)>=4, the anchor has type
(d,t)=(4,1),(4,2),or(5,2). The two-edge neighborhood is either a pair of
adjacent edges or a matching at degree four. At degree five it must be a
matching, since adjacent edges leave an independent four-set. These are the
four complete neighborhood shapes used by the proof.

Let H be the graph on the anchor's closed nonneighbors. It has order eight
or seven and independence number at most two. Its complement is triangle-free
and has independence number at most four: otherwise H would contain K5,
which would give one of G's vertices at least six triangle incidences,
contradicting t(v)<=4. Thus the previously completely verified triangle-free
alpha-four catalog supplies a complete cover for H up to isomorphism.

The triangle cap for H is9 in the (4,1) shape. Every vertex bears a triangle,
so the one-triangle neighbor inequality gives C(v)>=1+4-2=3. For (4,2) the
cap is10 simply because the anchor's two triangles are deleted. For (5,2),
the five neighbors have total incidence at least5 and their neighborhood
contains no triangle. Each triangle meeting N[v] contributes at most two
to that sum, giving C(v)>=3 and the cap9.

Filtering the complete catalog by these caps and by each H vertex's
incidence at most4 gives54 cases. The independent audit checks all36
labeled admissible neighborhood-edge patterns against the four shapes,
then rebuilds all54 necessary formulas. The formulas preserve every
possible cross edge between the neighborhood and H, enforce degree4..7,
triangle incidence1..4, exactly12 triangles, and an edge in every
four-vertex set. The anchor's degree and incidence are exact. The upper
degree7 follows d(v)-t(v)<=3 and t(v)<=4.

Every formula has a complete standalone integer RUP refutation, including
explicit checked empty clauses for initial unit-propagation contradictions.
The complete54-case receipt is q13_thirteen_seed_independent_audit.json.
There is no omitted case and no reliance on a solver timeout.

The seed proves q(13,3)>=13; no equality witness is asserted. The seventh
induction table retains every sixth-seed input and adds only q(9,2)>=13
and q(13,3)>=13. It changes85 exact conditional lower bounds monotonically.
Its complete packing consequence still requires the full graph census
and the outward-rounded seventeen-branch reassembly.
