# Excluding the E61/W293/T14 active profile

Consider a graph on 22 vertices with independence number at most five,
14 triangles, and degree multiset 7^4,6^11,5^2,4^3,3^2. This is the
E=61, W=293 profile. The proof below uses the eighth exact triangle table,
including q(9,2)>=13 and q(13,3)>=14. It does not assume that K5 is absent.

Let U consist of the vertices that belong to no triangle, and H be the
remaining vertices. The neighborhood of a vertex in U is independent,
so every vertex of U has ambient degree at most five. For a vertex of
ambient degree d, at most 14-q(21-d,4) triangles meet its closed
neighborhood. The budgets for degrees three, four and five are
respectively zero, three and five, since q(18,4)>=14, q(17,4)>=11 and
q(16,4)>=9.

Consequently both degree-three vertices belong to U, and every neighbor
of either also belongs to U. All possible free vertices are among the
two threes, three fours and two fives. Thus 2<=|U|<=7. A free vertex's
neighbors in H form an independent set and each lies in at least one
triangle. No triangle contains two such neighbors, as they would form
a triangle with the free vertex. Hence the exact required degree from
that free vertex into H is nonnegative and at most its budget: zero,
three or five according to its ambient degree.

The induced graph on U is triangle-free and has independence number at
most four. Indeed, an independent five-set I in U would have to dominate
H, since otherwise an undominated vertex extends it to an independent
six-set. Every triangle of G lies in H, whose total triangle incidence
is 42. Summing the closed-neighborhood budgets of I would then count
all 42 incidences at least once. But the five largest available budgets
sum to only 2*5+3*3=19. This contradiction excludes an independent
five-set in U.

## Complete catalog and assignment cover

The completely verified triangle-free alpha-four catalog therefore
covers every U of orders two through seven. For each catalog graph,
the verifier enumerates every assignment of exactly two ambient threes,
at most three ambient fours and at most two ambient fives. There are
20,808 assignments. Exactly 19,299 fail a required nonnegative
H-degree or its closed-neighborhood budget.

For each remaining assignment the verifier considers every nonempty
independent set I in U. Put a=|I|, h=|H|, and let k(u) be the exact
H-degree of u. Its neighborhood union in H has an integer size y in
the complete interval

    max(k(u): u in I) <= y <= min(h, sum(k(u): u in I)).

If r is the number of positive k(u), a triangle contains at most
min(3,r) vertices of that union: each separate H-neighborhood is
independent. Since every vertex of H lies in a triangle, at least
ceil(y/min(3,r)) triangles touch the union. When r=0 both y and this
lower bound are zero. The vertices outside the union in H have
independence number at most 5-a, since I is independent and has no
neighbors there. Their triangle count is at least q(h-y,5-a).
These disjoint triangle counts therefore require

    ceil(y/min(3,r)) + q(h-y,5-a) <= 14.

For every one of the 1,509 remaining assignments, an explicitly recorded
independent set violates this inequality for every integer y in its full
interval. No graph case remains. The receipt records all rejection
witnesses and a hash of the complete assignment transcript. Every
calculation is an integer calculation; no numerical LP or SAT result
is used.

The conclusion excludes this degree profile as an abstract graph. A
packing-density gain is credited only after applying the rule in the
complete inclusive graph census and reassembling every packing branch
with outward rounding.
