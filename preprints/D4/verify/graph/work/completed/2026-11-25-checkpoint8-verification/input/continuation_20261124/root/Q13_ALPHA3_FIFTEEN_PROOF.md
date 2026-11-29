# A complete proof that q(13,3) is at least fifteen

The previous complete proof gives q(13,3)>=14, where q(n,a) denotes the
minimum triangle count in a simple n-vertex graph of independence number
at most a. Suppose G has thirteen vertices, alpha(G)<=3 and exactly
fourteen triangles. The following complete anchor cover excludes this
last case. No graph attaining fifteen or sharpness claim is made.

Write d(v), t(v) and C(v) for degree, triangle incidence and the number of
triangles meeting N[v]. The exact previously proved inputs include
q(9,2)=13, q(10,2)>=20, q(8,2)>=8 and q(12,3)>=8.

## Positive incidences and minimum degree four

Degree at most two is impossible, since at least ten closed nonneighbors
would have independence number at most two and contain at least twenty
triangles. Thus every degree is at least three. For every vertex,
d(v)-t(v)<=3: its neighborhood has t(v) edges, and deleting an endpoint
of each edge leaves an independent set of size at least d(v)-t(v).

If a vertex v belongs to no triangle, N(v) is independent and d(v)<=3,
so d(v)=3. Its nine closed nonneighbors contain at least thirteen
triangles; hence C(v)<=1. A triangle meeting N(v) can contain at most one
of its vertices, because N(v) is independent. There are no triangles
through v. Therefore the sum of triangle incidences of the three
neighbors is at most one. Their degrees satisfy d(w)<=t(w)+3, so the
total number of edges from N(v) to the nine vertices outside N[v] is at
most 1+3(3-1)=7. But the independent three-set N(v) must dominate all
nine outside vertices, requiring at least nine edges. This contradiction
rules out every triangle-free vertex.

Now a degree-three vertex v has C(v)<=1 again, so its positive incidence
is exactly one. The three neighbors have exactly one edge, leaving an
isolated neighbor w. The only triangle meeting N[v] is the triangle
through v and the endpoints of that edge. Thus w belongs to no triangle,
already ruled out. Every degree is consequently at least four.

Deleting one vertex leaves twelve vertices with at least eight triangles,
so t(v)<=6. Thus 1<=t(v)<=6 and 4<=d(v)<=9.

## A K5 would already require more than fourteen triangles

Suppose C is a five-clique and H the other eight vertices. Every vertex
of C already lies in six triangles internal to C. Since every global
triangle incidence is at most six, there is no triangle meeting C other
than its ten internal triangles. In particular each vertex of H has at
most one neighbor in C: two such neighbors would form a new triangle.

Any independent triple in H would then have at most three neighbors in
the five-clique. It misses at least one vertex of C and together with
that vertex forms an independent four-set, which is forbidden. Hence
alpha(H)<=2. The eight vertices H contain at least q(8,2)>=8 triangles,
in addition to the ten triangles of C. This forces at least eighteen
triangles, contradicting fourteen. Therefore G has no K5.

This argument uses no positive lower bound for q(8,3). An earlier draft
incorrectly assumed such a bound and was rejected by the producer's
premise checks before certification. That failed draft and its failure
log are preserved in `q13_fifteen_rejected_attempt`; no result uses it.

## Eleven anchor shapes form a complete cover

The total incidence is42<4*13. Some vertex has incidence at most three.
If some vertex has incidence one or two, the four low-incidence anchor
shapes are the same as before: a single edge on four neighbors, two
adjacent edges on four neighbors, two disjoint edges on four neighbors,
or two disjoint edges on five neighbors. Their H=G-N[v] triangle caps are
respectively11,12,12,11. These follow from C(v)>=3,2,2,3, exactly as in
the preceding proofs. The formulas allow all global incidences in[1,6]
and all degrees in[4,9].

Otherwise every vertex has incidence at least three, and some anchor v
has incidence exactly three. Its degree is four, five or six. On four
neighbors the three-edge neighborhood is K3 plus an isolated vertex,
a three-leaf star, or a four-vertex path. On five neighbors the permitted
shapes are K3 plus two isolated vertices, a three-vertex path plus an
edge, or a four-vertex path plus an isolated vertex. On six neighbors it
must be three disjoint edges. Enumeration of all labeled three-edge
graphs, with independence at most three, checks that this list is complete.

For these seven shapes, the sum of neighbor incidences is at least3d(v).
Each triangle meeting N[v] contributes at most two, except that a triangle
wholly in N(v) contributes three. Thus

    3d(v) <= 2C(v) + triangles(N(v)).

This gives triangle caps for H of8,8,8 at degree four,7,6,6 at degree
five, and5 at degree six. For these cases the formulas allow global
incidences in[3,6] and degrees in[4,9]. The incidence sum rules out a
minimum incidence of four, so no other anchor class is needed.

For all eleven shapes, alpha(H)<=2. Its complement is triangle-free and
has independence number at most four because G has no K5. The completely
verified alpha-four triangle-free catalog at orders six, seven and eight
therefore covers every residual graph. Filtering only by the stated
triangle caps and individual-incidence cap six leaves exactly271 cases.
All32,35 or36 cross edges between the anchor neighborhood and H remain
unrestricted variables after their independent relabeling.

## Exact refutations and scope

Each necessary formula imposes the fixed anchor and residual graphs,
the proved degree/incidence ranges, exactly fourteen triangles, and an
edge in every four-set. The exact conjunction and bidirectional
cardinality primitives are unchanged. All271 formulas are rebuilt byte
for byte, and all saved RUP traces are checked with the independently
audited standalone integer checker. An initially inconsistent formula
is accepted only after the checker proves its explicit empty clause.

Every case is refuted. The earlier lower bound excluded fewer than
fourteen triangles; hence q(13,3)>=15. This graph theorem is not itself
a density certificate. Any gain still has to pass the complete packing
graph census and outward-rounded all-branch reassembly.
