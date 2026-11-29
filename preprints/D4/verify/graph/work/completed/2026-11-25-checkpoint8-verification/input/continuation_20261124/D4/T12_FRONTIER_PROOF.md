# Exact exclusions at the next T=12 weighted frontier

This lemma concerns the marked graph on22 vertices with61 edges,
independence number at most five and degrees in[4,7]. It also uses the
inherited20-vertex edge floor48 in the four-anchor case. The sixth seed
table has digest83085c80f236de8395b57de7f1fb2da148f4396c62d88f607f2586dc9a9b38b4.
Its alpha-four floors at orders14..18 are4,7,9,11,14. Assume T=12.

## Four degree-seven anchors

When exactly four degree-seven vertices occur, they form K4 by the
20-vertex edge floor48. Deleting an anchor leaves54 edges on21 vertices,
with at least nine triangles. Thus each anchor lies in at most three
triangles, exactly the three triangles it has in K4. No outside vertex
can meet two anchors, and sixteen distinct outside vertices must attach
to the four anchors. A degree-four vertex has at most12-q(17,4)=1
triangle meeting its closed neighborhood, so it cannot meet an anchor
lying in three triangles. Only degree-five and degree-six vertices can
attach. The profile is impossible whenever n5+n6<16.

## Complete free-part cover for the remaining profiles

Let U be the free vertices and H the triangle-bearing vertices. Only
degrees four and five can be free. The triangle-incidence budgets on
their H-neighborhoods are respectively1 and3, by q(17,4)>=11 and
q(16,4)>=9. An independent five-set in U would cover H with total
incidence at most15 instead of36, so alpha(U)<=4.

The profiles treated below all have n4>0 and n4+n5<=10. Therefore
|U|<=10 and |H|>=12. Also U is nonempty: a degree-four vertex has
incidence at most one, and the general free-neighbor inequality requires
at least4-12-1+11=2 free neighbors. Every free degree-four vertex has
U-degree three or four; every free degree-five vertex has U-degree two,
three or four. No K5 is possible: its ten triangles plus the two remaining
triangles could cover at most eleven triangle-bearing vertices, below|H|.

The complete triangle-free alpha-four catalog is replayed, including
all10089 exact augmentation maps. All representatives of orders1..10
with minimum degree at least two are tested. Every subset of the
vertices of U-degree at least three is chosen in turn as the ambient-
degree-four vertices; all others have ambient degree five. This gives
every possible degree labeling, without quotienting degree colors.

For every independent set I in U of size a, with r members of positive
H-degree and H-neighborhood union size y, enumerate the complete interval
max k_u<=y<=min(|H|,sum k_u). A necessary condition is

    ceil(y/min(3,r)) + q(|H|-y,5-a) <= 12.

For r=0 the first term is zero. It counts distinct triangles hitting the
union, since every union vertex is triangle-bearing and each triangle
meets a free vertex's neighborhood in at most one vertex. The remaining
triangles lie in a graph of independence number at most5-a. When a=4
the complement is a clique and has order at most four by the no-K5 result.
Thus the enumeration handles every possible overlap of H-neighborhoods.

Exactly126215 degree assignments are tested.124988 fail these necessary
union conditions, leaving1227 general cases. A given degree profile may
use only cases with no more free degree-four or degree-five vertices than
its total counts. Eight profiles have no such case:

    6^16,5^2,4^4; 6^17,4^5;
    7,6^14,5^3,4^4; 7,6^15,5,4^5;
    7^2,6^13,5^2,4^5; 7^2,6^14,4^6;
    7^3,6^11,5^3,4^5; 7^3,6^12,5,4^6.

Two more profiles have a small nonempty cover. The profile
7^3,6^10,5^5,4^4 has five cases with global case IDs0,1,11,15,20.
The profile7^2,6^12,5^4,4^4 has only case0. All six profile/case pairs
have exact integer linear infeasibility certificates, described next.

## Necessary integer type systems

For a fixed free part, a triangle-bearing vertex has a type(P,d,t), where
P is its U-neighborhood mask, d its ambient degree, and t its positive
triangle incidence. The mask P is independent and avoids every free
vertex with zero H-degree. Let p=|P| and d_H=d-p>=2. An independent set
of free vertices with zero H-degree can be added to any independent set
of H; this gives an upper bound a_H on alpha(H).

Every generated type must obey all the following necessary inequalities:

* t>=1 and t>=d-5, using the ambient neighborhood's independence bound;
* t is at least the balanced-part edge lower bound on a d_H-vertex
  neighborhood with independence number at most a_H;
* t>=d-12+q(21-d,4)-p by the general free-neighbor inequality;
* t<=12-q(21,5,61-d), from deleting this vertex in G;
* t<=12-q(21-d,4), from its closed-neighborhood complement;
* t<=C(d_H,2);
* t<=12-q(|H|-1,a_H,E_H-d_H), from deleting it in H;
* if a_H>1, t<=12-q(|H|-1-d_H,a_H-1), from closed
  nonneighbors inside H.

Here q(n,a,e) is the proved exact-table lower bound at that edge count;
an inadmissible edge count excludes the type. There is one further
necessary adjacency test. If a free vertex u and the proposed vertex are
nonadjacent, their common nonneighbors include at least20-d(u)-d
vertices of independence number at most three. At least k_u distinct
triangles hit N_H(u), and none lies entirely in these common nonneighbors.
Consequently k_u+q(20-d(u)-d,3)<=12. A type violating this condition
must include u in P; otherwise it is excluded.

Nonnegative integer type multiplicities have exact population, ambient
degree counts, total triangle incidence36, and H-neighbor count k_u for
each u. The weighted incidence at each free u is at most its budget1 or3.
Every independent subset I in U has at most the table-permitted number
of H-common nonneighbors. In addition, the complete union-size test above
gives exact necessary lower and upper bounds on the number of H-vertices
whose masks meet I. These are imposed as integer linear inequalities.
Allowing real rather than integer multiplicities only enlarges the
feasible set, and therefore makes infeasibility certificates safe.

The pure exact generator is t12_frontier_constraints.py, extending the
previously frozen catalog_type_constraints_v2.py by the full union range
bounds. The six supplied certificates contain positive integer
multipliers y for selected rows of A x<=b. Replay reconstructs every
integer coefficient and checks yA>=0 coordinatewise and yb<0. Since
x>=0 would imply0<=yAx<=yb<0, each case is impossible. No numerical
solver status or floating-point dual is accepted as proof.

The complete free-part cover, six exact contradictions, and four-anchor
capacity rule are applied inside the inclusive graph census. Only the
subsequent outward-rounded seventeen-branch maximum is reported as the
improved all-packings ceiling.
