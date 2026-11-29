# Direct exclusion of every four-anchor T12 profile in the degree range

Assume22 vertices,61 edges, independence number at most five, exactly
12 triangles, all degrees between four and seven, exactly four degree-
seven vertices, the inherited20-vertex edge floor48, and the sixth
certified triangle table.

The four degree-seven anchors form K4. Deleting an anchor leaves54
edges on21 vertices, with at least nine triangles, so each anchor lies
in exactly its three K4 triangles. There are no other triangles touching
an anchor. Its four outside neighbors form an independent set, and an
outside vertex cannot meet two anchors. Thus there are sixteen distinct
attached outside vertices and exactly two unattached outside vertices.

A degree-four vertex's closed-neighborhood complement contains17
vertices of independence number at most four and at least11 triangles.
Only one triangle can meet its closed neighborhood. It cannot attach
to an anchor, since each anchor lies in three triangles. Hence all
degree-four vertices are among the two unattached vertices; n4<=2.

For an attached degree-five vertex, the closed-neighborhood complement
has at least q(16,4)=9 triangles. At most three triangles meet its closed
neighborhood. Its neighboring anchor already belongs to three triangles,
so no triangle entirely outside the anchors can contain this degree-five
vertex. Its outside triangle incidence is zero.

For an attached degree-six vertex, the closed-neighborhood complement
has at least q(15,4)=7 triangles. At most five triangles meet its closed
neighborhood. The three K4 triangles at its neighboring anchor are
distinct from all triangles outside the anchors. Consequently its
outside triangle incidence is at most two.

An unattached degree-four, degree-five, or degree-six vertex has triangle
incidence at most one, three, or four respectively. The first two bounds
are the closed-neighborhood bounds above, and the last follows by
deleting the vertex, leaving55 edges on21 vertices with at least eight
triangles. It lies in no anchor triangle, so these are also outside
triangle-incidence bounds.

Let n4,n5,n6 count the outside ambient degrees. The outside count is18,
and the outside sum of ambient degrees is122-4*7=94. Subtracting five
times18 gives n6-n4=4. Let u6,u5,u4 count the two unattached vertices;
u4=n4 and u6+u5+u4=2. Summing all outside triangle-incidence bounds gives

    2(n6-u6)+4u6+3u5+u4 = 14-u6 <= 14.

The K4 contributes four triangles; the other eight triangles are entirely
outside the anchors and require24 outside triangle incidences. The
contradiction14<24 excludes every such four-anchor T12 profile.

Replay verifies the exact triangle and edge inputs and every possible
nonnegative count assignment for the two unattached vertices. This direct
lemma supersedes the seven-case four-anchor SAT exclusion in later
censuses. The older CNFs, proof traces, independent replays, and accepted
v21/v22 banks remain unchanged as separate corroborating evidence.
