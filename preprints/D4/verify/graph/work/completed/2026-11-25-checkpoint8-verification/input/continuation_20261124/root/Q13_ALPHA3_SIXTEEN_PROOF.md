# A complete proof that q(13,3) is at least sixteen

The corrected and independently checked previous proof gives q(13,3)>=15.
Here q(n,a) is the minimum triangle count of a simple n-vertex graph with
independence number at most a. Suppose G has thirteen vertices,
independence number at most three and fifteen triangles. We give a
complete finite refutation, without a sharpness assertion.

Write d(v), t(v), C(v) for degree, triangle incidence and the number of
triangles meeting N[v]. The proved inputs are q(9,2)=13, q(10,2)>=20,
q(8,2)>=8, q(7,2)>=4 and q(12,3)>=8.

## Degree and incidence restrictions

Degree at most two would leave at least ten closed nonneighbors with
independence number at most two and at least twenty triangles. Hence
d(v)>=3. As before, d(v)-t(v)<=3 by removing an endpoint of each edge
in the neighborhood. Deleting one vertex gives t(v)<=15-8=7, so d(v)<=10.

There is no triangle-free vertex. Such a vertex v would have an
independent neighborhood and degree three. Its nine closed nonneighbors
contain at least thirteen triangles, so C(v)<=2. Because N(v) is
independent, the sum of its neighbors' triangle incidences is at most
two. Their degree bound d(w)<=t(w)+3 then gives at most2+3(3-1)=8
edges from N(v) to the nine vertices outside N[v]. The independent
three-set N(v) must dominate those nine vertices, requiring at least
nine edges, a contradiction. Thus every incidence is positive.

At a degree-three vertex C(v)<=2, so t(v)<=2. In particular if every
incidence is at least three, every degree is at least four. The total
incidence is45<4*13, so either there is an incidence-one/two vertex or
the minimum incidence is exactly three. These cases are exhaustive.

## A five-clique is impossible

Suppose C is a K5 and H the other eight vertices. Each clique vertex has
six internal incidences and at most seven total, so the sum of extra
triangle incidences over C is at most five. Let a be the number of
triangles with two vertices in C and one in H. Each contributes two to
that sum, hence a<=2. If k(w) is the number of neighbors of w in C, then
a=sum(binomial(k(w),2):w in H). Thus k(w)<=2 for every w, and at most
two vertices of H have k(w)=2.

H contains at most five triangles. It cannot have independence number
at most two, which would force at least q(8,2)>=8 triangles. Therefore
H has an independent triple. Every independent triple I in H must
dominate C, so its attachment sum is at least five. With k<=2 and at
most two vertices of attachment two, this forces both such vertices to
exist and to belong to every independent triple. Thus a=2. Deleting
either one leaves seven vertices with independence number at most two,
containing at least four triangles. On the other hand H has at most
15-10-a=3 triangles. This contradiction excludes K5. All statements use
nonnegative exact triangle counts; no bound on q(8,3) is assumed.

## Thirteen complete anchor shapes

If there is an incidence-one or incidence-two vertex v, the possible
(d(v),t(v)) pairs are(3,1),(3,2),(4,1),(4,2),(5,2). On three neighbors,
the two new shapes are a single edge and a two-edge path. In the first
case all three neighbors bear triangles, so the one-triangle-neighbor
lemma gives C(v)>=2. In the second case C(v)>=t(v)=2. Hence both have
at most thirteen triangles in H=G-N[v].

The other four shapes are the previous single edge on four neighbors,
two adjacent or disjoint edges on four neighbors, and two disjoint edges
on five neighbors. Their residual triangle caps are12,13,13,12. These
six classes allow global incidences in[1,7] and degrees in[3,10].

If the minimum incidence is three, choose an incidence-three vertex.
Its degree is four, five or six. The seven three-edge neighborhoods are
the same complete list as in the preceding proof: K3, star or path on
four vertices; K3 with two isolates, a three-vertex path plus an edge,
or a four-vertex path plus an isolate on five vertices; and three
disjoint edges on six vertices. All global incidences are at least
three and degrees at least four in this branch.

The exact inequality3d(v)<=2C(v)+triangles(N(v)) gives residual triangle
caps9,9,9 at degree four,8,7,7 at degree five, and6 at degree six.
These classes allow global incidences in[3,7] and degrees in[4,10].

Every residual H has independence number at most two; its complement
is triangle-free with independence number at most four because K5 was
excluded. The completely verified alpha-four triangle-free catalog
therefore covers all its types, now including order nine. The relevant
catalog counts at orders6,7,8,9 are32,71,179,290. Filtering only by each
triangle cap and individual incidence at most seven leaves exactly376
cases. The verification enumerates all177 labeled allowed neighborhood
graphs and checks that each maps to exactly one of the thirteen shapes.

For each case, independently relabel the anchor neighborhood and H.
Every cross edge remains a variable. The formulas impose the stated
degree/incidence intervals, fixed graphs, exactly fifteen triangles and
an edge in every four-set. Every triangle conjunction and cardinality
condition is exact. All376 CNFs are regenerated byte for byte and all
RUP traces are checked in full by the standalone integer checker.

Every case is refuted. Together with the previous complete lower bound,
this proves q(13,3)>=16. This graph theorem contributes to a packing
bound only through a subsequent full census and outward all-branch
assembly. It does not establish an optimum for the packing strategy.
