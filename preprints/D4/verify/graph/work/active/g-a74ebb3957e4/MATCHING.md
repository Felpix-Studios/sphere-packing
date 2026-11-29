# W286: two disjoint free edges

There is no graph with 22 vertices, independence at most five, degrees four
through seven, 13 triangles, and triangle-free part U consisting of two
disjoint edges whose four endpoints all have ambient degree five. Use the
verified seed11 triangle floors. This applies to representative 6, not the
whole two-anchor profile.

Let H be the 18 triangle-bearing vertices. Each free vertex u has a set
A(u) of four neighbors in H. These are independent and their triangles are
distinct. All their triangles hit N[u]. At most 13-q(16,4)=4 triangles hit
N[u], so each member of every A(u) lies in exactly one triangle. The sets
for endpoints of the same free edge are disjoint. Consequently each vertex
of their union Y has one or two free neighbors, never three.

For nonadjacent u,v in U, H outside A(u) union A(v) has independence at
most three: add u and v to any independent set there. If their intersection
has size at least two, the outside has at least 12 vertices, hence at least
q(12,3)=10 triangles. The four independent vertices of A(u) already hit
four distinct triangles, none in that outside. This gives at least 14, a
contradiction. There are only four nonadjacent pairs in U. If s counts the
doubly attached vertices, we have s<=4, |Y|=16-s, and |H outside Y|=2+s.

Every w in H outside Y touches Y. Indeed, for any u, its five independent
neighbors dominate w, and w touches no free neighbor. Take a neighbor y in
Y of w. It has exactly one incident triangle. It cannot have degree seven:
an open neighborhood with only one edge then contains an independent six.
If its degree is d=4,5,6, at least h=d-2 of its neighbors are bearing.
Among all these bearing neighbors there is exactly one edge. If w bears
five or more triangles, at least 5+h-2 distinct triangles meet N[y]: count
the five at w, then one at each remaining bearing neighbor except for one
possible duplication at the unique adjacent pair. Even if both endpoints
share several triangles the same bound holds by using the *larger* of their
two incidence counts. For d=4,5,6 the respective minima 5,6,7 exceed the
closed-neighborhood budgets 13-q(21-d,4)=2,4,6. Thus w bears at most four.

The sum of triangle incidences is now at most (16-s)+4(2+s)<=36, but 13
triangles require 39. `check_d4_matching.py` checks the seed inputs, the
representative and the integer inequalities. No solver or trace is needed.
