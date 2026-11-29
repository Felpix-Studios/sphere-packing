# Six triangles are forced on fifteen vertices with independence number at most four

The previously proved floors are q(15,4) ≥ 5, q(10,3) ≥ 4 and
q(11,3) ≥ 6. The complete, independently checked graph refutation and
explicit witness now establish the sharp abstract seed q(14,4)=4.

Suppose a fifteen-vertex simple graph G with independence number at most
four had at most five triangles. The earlier floor makes the count exactly
five. Deleting any vertex leaves a fourteen-vertex graph with independence
number at most four and at least four triangles. Thus every vertex is on
at most one triangle. The total triangle incidence is fifteen, so all fifteen
vertices are on exactly one triangle: the five triangles partition the
vertices.

For each vertex v, its open neighborhood has exactly one edge, because an
edge within that neighborhood corresponds to a triangle through v. Its
independence number is therefore d(v)-1. Since G has independence number at
most four, d(v) ≤ 5. A vertex of degree at most three would leave at least
eleven vertices outside its closed neighborhood, of independence number at
most three, forcing six triangles. Thus every degree is four or five.

If d(v)=4, the ten vertices outside N[v] have independence number at most
three and contain at least four triangles. Hence at most one triangle meets
N[v]. This one must be the unique triangle through v. But only two of the
four neighbors of v lie on that triangle. Any other neighbor belongs to a
different triangle, because every vertex belongs to exactly one; that second
triangle also meets N[v], a contradiction. Degree four is impossible.

Every vertex would therefore have degree five. The degree sum would be
15·5=75, which is odd, contradicting the handshake identity. Consequently
q(15,4) ≥ 6. This is an elementary universal lower bound; no claim of
sharpness is made here. No SAT search is used in this parity argument.

For example, summing the lower bound q(15,4) ≥ 6 over all sixteen vertex
deletions in a sixteen-vertex graph gives 13T ≥ 16·6, hence q(16,4) ≥ 8.
The finite triangle induction propagates the stronger seed further. A lower
packing ceiling requires the complete graph census and global branch replay.
