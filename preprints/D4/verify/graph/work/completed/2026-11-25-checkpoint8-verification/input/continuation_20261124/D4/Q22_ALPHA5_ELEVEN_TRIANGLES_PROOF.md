# Every 22-vertex alpha-five graph has at least eleven triangles

The sixth seed table has digest
83085c80f236de8395b57de7f1fb2da148f4396c62d88f607f2586dc9a9b38b4
and gives q(22,5)>=8, q(14,4)>=4, q(15,4)>=7, q(16,4)>=9,
q(17,4)>=11. This argument concerns unrestricted simple graphs and uses
no edge count, packing geometry, or degree cap.

Suppose a graph on22 vertices with alpha<=5 has8<=T<=10 triangles.
Every degree is at least five: a lower degree leaves at least seventeen
closed nonneighbors with alpha<=4 and at least eleven triangles.

Let U be the free vertices and H the triangle-bearing vertices. A vertex
in U has an independent neighborhood and thus degree exactly five. Its
sixteen closed nonneighbors contain at least nine triangles. Therefore
T>=9 and the triangle incidence on its H-neighborhood is at mostT-9<=1.
If U contained an independent five-set, its neighborhoods would cover H,
giving total triangle incidence at most five instead of3T>=24. Thus
alpha(U)<=4. Each U-vertex has at most four U-neighbors and must have at
least one H-neighbor. The budget forces exactly four U-neighbors and
one H-neighbor, and T=10.

Since U is triangle-free with alpha<=4, q(14,4)>=4 gives |U|<=13 and
|H|>=9. An independent four-set in U, for example any U-neighborhood,
has at most four H-neighbors. At least five H-vertices remain, forming
a clique because otherwise they would extend the independent set to six.
This K5 accounts for all ten triangles, so every triangle-bearing vertex
would be among its five vertices, contradicting |H|>=9. Hence U is empty.

The general free-neighbor inequality from TRIANGLE_INCIDENCE_PROOF.md
then gives t(v)>=d(v)-T+q(21-d(v),4). At degrees five and six this is at
least four and three respectively. At degree seven the neighborhood
bound t(v)>=d(v)-5 gives at least two; that same bound gives at least
three for all degrees at least eight. Thus every vertex lies in at least
two triangles. The incidence sum would be at least44, whereas3T<=30.
Contradiction. The old induction excludes T<8, completing q(22,5)>=11.

This is a universal lower triangle count, not a sharpness claim. Its
packing consequence is accepted only through the full census and global
outward-rounded branch assembly.
