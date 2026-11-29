# Exact reduction of the four W283,T12 profiles

This reduction assumes22 vertices,61 edges, independence number at most
five, exactly12 triangles, and one of these four degree multisets:

* 6^15,5^4,4^3;
* 7,6^12,5^7,4^2;
* 7^2,6^9,5^10,4;
* 7^3,6^6,5^13.

The first three profiles have a degree-four vertex. Its incidence is at
most12-q(17,4)=1, and the general free-neighbor inequality requires at
least4-12-1+q(17,4)=2 free neighbors, so the free set U is nonempty.

The last profile has no degree-four vertex, so it requires a separate
argument. If U were empty, every degree-five vertex would have triangle
incidence at least5-12+q(16,4)=2. Every degree-six and degree-seven
vertex has incidence at least one and two respectively, because its
neighborhood has independence number at most five. The total incidence
would be at least13*2+6*1+3*2=38, exceeding3*12=36. Thus U is also
nonempty in this last profile.

All four profiles therefore satisfy the hypotheses of the complete
free-part cover in T12_COMPLETE_FREEPART_PROOF.md. The proof of that
cover uses the degree-four hypothesis only to establish U nonempty.
The remaining facts hold here: free vertices have ambient degree four
or five; their H-incidence budgets are one or three; alpha(U)<=4 and
|U|<=13; K5 is impossible by the degree incidence caps1,3,4,3.
The exact319303-coloring,1366-case cover is consequently complete.

Filtering by the available ambient degree counts gives1,188,803 and279
cases respectively. The necessary type matrices are exactly the
already proved complete-union type systems. A total of1269 cases have
positive integer Farkas vectors; exact replay checks yA>=0 and yb<0.

The zero-anchor and three-anchor profiles have no remaining case and
are fully excluded. The one-anchor and two-anchor profiles each retain
only global case1: a five-cycle of free ambient-degree-five vertices,
each with three H neighbors. Their H degree multisets are respectively
7,6^12,5^2,4^2 and7^2,6^9,5^5,4.

The type reduction alone does not exclude those last two graphs. Full
graph searches or refutations are separate evidence; an interrupted
search is not a proof. The exact reduction receipt records these two
remaining cases explicitly.
