# Excluding eleven triangles at E=61 under the inherited degree cap

Let G have22 vertices,61 edges, alpha<=5 and maximum degree seven.
In the application the degree cap follows from the inherited21-vertex
edge floor54. This proof excludes exactly T=11. It does not assert an
unrestricted q(22,5)>=12 bound.

The sixth seed table has digest
83085c80f236de8395b57de7f1fb2da148f4396c62d88f607f2586dc9a9b38b4.
Its unrestricted alpha-four floors at orders14..18 are4,7,9,11,14.
Write U for the vertices in no triangle and H for the other vertices.

The structural and complete-catalog argument is the one in
E61_T10_FREEPART_PROOF.md, with the following updated prerequisites and
counts; they are all rechecked by a separately frozen source. Degree at
most three is impossible because q(18,4)>=14. A degree-four vertex and
its entire neighborhood are free because q(17,4)>=11 equals T. A free
degree-five vertex has H-neighborhood triangle incidence at most two,
since q(16,4)>=9. Independent five-sets in U would cover H with total
incidence at most ten instead of33, so alpha(U)<=4 and |U|<=13.

The set U cannot be empty: degree four is then excluded, and degree five
would have incidence at most11-9=2 while the general free-neighbor
inequality requires at least5-11+9=3. All degrees would be at least six,
contradicting degree sum122. The free graph has degrees three or four;
an ambient-four vertex has U-degree four, and the other vertices have
ambient degree five and H-degree one or two. The graph contains no K5:
its ten triangles would leave only one other triangle, so at most eight
vertices could be triangle-bearing, whereas |H|>=9.

The exact alpha-four triangle-free catalog is replayed through order13,
including all10089 augmentation maps. For every graph of orders1..13,
every subset of its U-degree-four vertices is tested as the possible
ambient-four vertices. For every independent set I of size a in U, with
r positive H-degrees and union Y of H-neighborhoods of size y, replay
tests every integer y in the full allowed interval and requires

    ceil(y/min(3,r)) + q(|H|-y,5-a) <= 11.

The first term is zero when r=0. At a=4 the remaining graph is a clique,
of order at most four by the no-K5 result. This exhausts29265 ambient
degree assignments and leaves exactly the same eight cases as the
previous proof, all ambient degree five: U8/ID178; cubic U10/IDs268,281,
299,312; U11/IDs33,61 with degrees3^10,4; U12/ID0 with degrees3^8,4^4.
No independent four-set is assumed for small U; all orders are covered.

For U8, each independent triple still permits only union size six.
Every nonadjacent pair extends to such a triple, as verified by all
sixteen explicit extension maps. Hence each H-vertex can meet at most
one U-vertex, giving capacity14 for16 crossing edges, a contradiction.

The H-vertices have degrees five, six or seven. Deleting one leaves
56,55 or54 edges on21 vertices; the exact triangle floors are7,8,9.
Thus their triangle-incidence caps are4,3,2 respectively. In particular
every H-incidence is at most four; incidence four forces degree five;
incidence one forces degree at most six by the neighborhood independence
bound. Each H-vertex has at most four U-neighbors.

Every free vertex with two H-neighbors forces both to have incidence one.
For U11, twenty such crossing edges force at least five incidence-one
H-vertices, giving total incidence at most29 instead of33. For U12,
sixteen edges force at least four, giving total at most28 instead of33.

For U10, twenty edges force m>=5 incidence-one vertices in H12. The
bound m+4(12-m)>=33 requires m<=5, so m=5. The other seven H-vertices
must all have incidence four and therefore degree five. The degree sum
on H is at most5*6+7*5=65, whereas its actual sum is122-50=72. This
excludes all four cubic U10 representatives. All eight cases are closed.

Every changed floor, union test, catalog map and final capacity is replayed
exactly. A new packing ceiling is counted only after the complete inclusive
census and outward-rounded seventeen-branch assembly.
