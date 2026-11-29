# Five triangles are forced on fifteen vertices with independence number at most four

The independently replayed induction using q(10,3) ≥ 4 and q(14,4) ≥ 3
already gives q(15,4) ≥ 4 and q(11,3) ≥ 6. Suppose a fifteen-vertex graph G
of independence number at most four has only four triangles. Let U be the
vertices belonging to no triangle and H its complement. Both sets are
nonempty: four triangles use at most twelve vertices, and at least one
triangle exists.

For any u in U, its open neighborhood is independent, so d(u) ≤ 4. If
d(u) ≤ 3, at least eleven vertices outside N[u] have independence number at
most three, forcing six triangles. Therefore every u in U has degree four.
Its ten nonneighbors have independence number at most three and contain at
least four triangles, which accounts for all triangles of G. Consequently
every neighbor of u also belongs to U. There are no edges between U and H.

The four neighbors of any u in U are independent. Adjoining one vertex of
the nonempty set H gives an independent set of size five, a contradiction.
Thus q(15,4) ≥ 5. This is a universal lower bound, not a sharpness claim.

The argument was proposed independently by the D4 branch worker and reviewed
by the root verifier. Its prerequisites and its integer implications are
recomputed in audit_q15_q16_seeds.py. Global density claims additionally
require the complete graph census and all seventeen geometric branches.
