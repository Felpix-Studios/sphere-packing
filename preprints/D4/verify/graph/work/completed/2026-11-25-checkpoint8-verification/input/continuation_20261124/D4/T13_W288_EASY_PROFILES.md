# Two exact T13,W288 profile exclusions

Both claims concern22 vertices,61 edges, independence number at most
five, exactly13 triangles and the sixth certified triangle table.

## Two anchors, fourteen sixes, six fours

The degree profile is7^2,6^14,4^6. If the free set U were empty, each
degree-four vertex would have incidence exactly two and its closed
neighborhood would meet only those two triangles. Its four bearing
neighbors must lie in the two triangles, so the corresponding two
neighborhood edges form a matching and each neighbor has incidence one.
Thus the six degree-four vertices would be independent, impossible.
This is the same local argument used in T13_W289_FREEPART_PROOF.md.

Every free vertex here has ambient degree four and H-degree at most two.
Thus1<=|U|<=6, |H|>=16, and alpha(U)<=4 because an independent five-set
would cover all39 triangle incidences with budget at most ten. A K5
would leave only three other triangles and could cover at most14 bearing
vertices, contradicting |H|>=16.

Replay tests all58 certified triangle-free alpha-four graphs of orders
one through six.49 fail the degree condition0<=4-d_U<=2. Eight more
fail the full independent-union triangle bound at T13. Only the
five-cycle remains, all five ambient degrees four and all H-degrees two.
The analytic triangle-set equality argument from T13_W289_FREEPART_PROOF.md
then gives a contradiction: nonadjacent cycle vertices have the same
two incident triangles; complementary-cycle connectivity and pairwise
disjoint H-neighborhoods require each triangle to contain five vertices.

## Four anchors, eight sixes, six fives, four fours

The degree profile is7^4,6^8,5^6,4^4, and the inherited20-vertex edge
floor is48. The anchors form K4. Each anchor has at most four triangle
incidences, three already inside K4. Doubled outside attachments form a
matching, as proved in T13_K4_ATTACHMENTS_PROOF.md. Degree-four vertices
cannot attach, because their closed-neighborhood budget is two, below
an anchor's three K4 triangles. Only fourteen outside vertices are
eligible for the sixteen attachment incidences, so exactly two doubled
attachments form a perfect matching and every eligible vertex attaches.
All four extra anchor incidences are exhausted by these two triangles.

The doubles have degree six. A degree-five double would have closed-
neighborhood budget13-q(16,4)=4, but its two neighboring anchors meet
all four K4 triangles plus its own double-anchor triangle. The two doubles
have degree six; the remaining attached vertices are six degree-six
singles and six degree-five singles. The four degree-four vertices are
unattached. Each anchor's four outside neighbors S_i form an independent
set, since no additional anchor triangle is available.

For a single, its neighboring anchor now has incidence four. Its outside
triangle incidence is at most zero at degree five and two at degree six,
using closed-neighborhood budgets four and six. A double's two anchors
meet five triangles, leaving its outside incidence at most one. A low
degree-four vertex has outside incidence at most two. There are seven
triangles entirely outside the anchors, requiring21 incidences. The
sum of the preceding caps is6*0+6*2+2*1+4*2=22. Therefore the total
deficit is at most one: no degree-six single has incidence zero, at most
one has incidence one, at least five have incidence two, and at least
three low degree-four vertices have incidence two.

Choose a low vertex v of incidence two. Its closed-neighborhood budget
is two, so it cannot neighbor a double: that double's anchor triangle
would be an additional triangle meeting N[v]. Vertex v must meet every
S_i. If it missed S_i, choose an anchor j outside i's matched pair;
j is nonadjacent to all four vertices of S_i and to v, producing an
independent six-set. Since v has degree four and neighbors no double,
it has exactly four single neighbors, one in each S_i.

The two triangles at v require at least three bearing single neighbors.
Any incidence-two neighbor must belong to both triangles, since they
exhaust all triangles meeting N[v]. At most one neighbor can do so: two
distinct common neighbors would make the two triangles identical.
There is at most one incidence-one degree-six single globally, and the
degree-five singles are free. Thus v has at most two bearing neighbors,
a contradiction. Replay checks all three perfect matchings and all15
pairs of distinct edges on a four-vertex neighborhood.
