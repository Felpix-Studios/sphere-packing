# Excluding the E62/W308/T12 active profile

The claim concerns a22-vertex graph with62edges,12triangles, independence
number at most5, and ambient degrees8^1,7^7,6^5,5^1,4^8. All triangle
bounds are taken from the seventh exact table, with q(9,2)>=13 and
q(13,3)>=13 in addition to the earlier certified seeds.

Let U be the vertices lying in no triangle and H the other vertices.
For a vertex of degree d, at most12-q(21-d,4) triangles meet its closed
neighborhood. In particular the budgets at degrees4 and5 are1 and3.
Any free vertex has an independent neighborhood, so its degree is at most5.
Thus U contains at most eight ambient fours and at most one ambient five,
and has at most nine vertices.

The free part is nonempty. Otherwise every degree-four vertex has
triangle incidence one (its closed-neighborhood budget is one), and all
four of its neighbors bear triangles. The one-triangle neighbor lemma
gives t(w)+4-2<=1 at any neighbor w, contradicting t(w)>=1.

If u is free, its H neighbors are independent. Each bears at least one
triangle, and no triangle can meet two such neighbors, as that would make
a triangle through u. Therefore the sum of their triangle incidences is
at most u's closed-neighborhood budget. In particular a free four has
at most one neighbor in H, and a free five at most three. Given U's exact
internal degrees, the required H-degrees are d_G(u)-d_U(u); these must lie
in [0,1] at a four or [0,3] at a five.

The graph induced on U is triangle-free and has independence number at
most four. If an independent five-set I existed in U, every vertex of H
would neighbor I, or it would extend I to an independent six-set. Thus all
36 triangle incidences in H would be counted by the sum of the H-neighbor
incidences of I. Its budgets sum to at most7 (four fours and one five),
or5 if it has no five. Both are smaller than36.

The whole graph contains no K5. The triangle incidence caps are1,3,5,4,3
at ambient degrees4,5,6,7,8, respectively. The first two follow from the
closed-neighborhood bounds. The last three follow by deleting the vertex:
q(21,5,56)>=7, q(21,5,55)>=8, and q(21,5,54)>=9. Each cap is less than
the six triangles containing a vertex of K5.

## Complete finite cover

The previously completely checked triangle-free alpha-four catalog covers
every possible U on one through nine vertices up to relabeling. For every
catalog graph, enumerate every assignment of at most eight ambient fours
and one ambient five. There are5146 assignments. Exactly4945 fail the
necessary H-degree bounds above.

For each of the201 remaining assignments and every nonempty independent
set I in U, put a=|I|, h=|H|, and let k(u) be the required H-degree of u.
The union N_H(I) has some integer size y in the complete interval

    max(k(u):u in I) <= y <= min(h,sum(k(u):u in I)).

Let r be the number of u in I with k(u)>0. Every vertex of N_H(I) lies in
a triangle meeting that union. Because each N_H(u) is independent, a
triangle meets at most min(3,r) vertices of the union. Thus the number of
triangles touching the union is at least ceil(y/min(3,r)); the value is
zero when r=0. The complement H minus N_H(I) has independence number at
most5-a, so a necessary condition is

    ceil(y/min(3,r)) + q(h-y,5-a) <= 12.

For a=4 the complement is a clique. It also has at most four vertices
because K5 is forbidden. This gives the further necessary condition
h-y<=4. All values are evaluated as exact integers.

Each of the201 assignments has an explicitly recorded independent set for
which no integer y in the full interval satisfies these necessary
conditions. No graph case remains. The output records every rejection
witness and a hash of the complete assignment transcript.

This is a complete combinatorial exclusion of the stated ambient degree
profile. It does not by itself change a packing-density ceiling; the new
rule must be inserted into the full inclusive census and all seventeen
packing branches must be reassembled with outward rounding.
