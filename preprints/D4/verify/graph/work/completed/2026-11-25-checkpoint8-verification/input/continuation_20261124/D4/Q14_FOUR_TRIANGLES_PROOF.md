# The sharp unrestricted triangle floor q(14,4)=4

Here q(n,a) is a proved lower bound on the number of triangles in every
simple n-vertex graph with independence number at most a. All table values
used in this proof come from the frozen second seed table, whose digest is
94cdd97254bd290edcb7f37999dd29becaacbb90576269c78e48bf0762a83340.
In particular q(14,4)>=3, q(10,3)>=4 and q(9,3)>=1 were proved before this
argument. No value derived from the new q(14,4)>=4 conclusion is used here.

## Reduction to a small triangle-free induced graph

Suppose a graph G on fourteen vertices has alpha(G)<=4 and at most three
triangles. The old floor makes its triangle count exactly three. Every
vertex has degree at least four: a vertex of degree at most three leaves
at least ten vertices outside its closed neighborhood, with independence
number at most three, and therefore at least four triangles. Every vertex
has degree at most seven: an eight-vertex neighborhood with independence
number at most four has at least four edges. This last edge bound follows
by choosing one endpoint of each edge as a vertex cover; hence any graph
on d vertices with m edges has independence number at least d-m.

Let U consist of the vertices in no triangle, and H=V(G)\U. Every vertex
of U has degree exactly four, because its neighborhood is independent.
There are at most nine vertices in H, so |U|>=5. For u in U, the nine
vertices outside N[u] have independence number at most three and hence
contain at least one triangle. Thus N(u) meets at most two of the three
triangles. The vertices of N(u) are independent, so each such triangle
meets N(u) in at most one vertex. Consequently the sum of triangle
incidences over N_H(u) is at most two, and |N_H(u)|<=2. The degree of u
inside U is therefore between two and four.

There is no independent four-set I inside U. If one existed, its
neighborhoods would cover H, since an uncovered vertex could be added to
I. The total triangle incidence on H is nine; the four neighborhoods
together have incidence at most eight, a contradiction. Thus alpha(U)<=3.
Since U is triangle-free, q(9,3)>=1 also gives |U|<=8. We have reduced to
5<=|U|<=8, with U triangle-free, alpha(U)<=3 and degrees in [2,4].

## Exact catalog cover and safe further pruning

The frozen triangle_free_catalog.json and triangle_free_catalog_verify.py
give a complete isomorphism cover of all triangle-free graphs through
nine vertices. The verifier checks all 29,751 augmentation maps exactly:
each independent neighborhood in each preceding representative is
included, and the supplied permutation preserves every edge and nonedge.
Induction on order proves completeness. Canonical labeling software is
not used or trusted by replay.

For each surviving U representative let h=14-|U| and
k_u=4-deg_U(u). These are the necessary numbers of H-neighbors. Let Z
be the vertices with k_u=0. An independent subset of Z can be joined to
any independent subset of H, so alpha(H)<=4-alpha(Z). Rejecting when the
old table forces more than three triangles in H is valid.

For a single u, the subgraph H\N_H(u) has independence number at most
three. The triangles it contains are disjoint from those hitting N_H(u).
The latter number equals the sum of the triangle incidences of the
H-neighbors of u, because this neighborhood is independent. Thus this
sum is at most min(2,3-q(h-k_u,3)). Since every H-vertex has at least one
triangle incidence, k_u cannot exceed this budget.

More generally, let I be a nonempty independent subset of U of size a,
let r be the number of its members with k_u>0, and let
Y=union_{u in I} N_H(u). Its unknown size y lies between max k_u and
min(h,sum k_u). Every vertex of Y is on a triangle. Each triangle
contains at most min(3,r) vertices of Y, since it contains at most one
neighbor of any member of I. At least ceil(y/min(3,r)) triangles hit Y.
The graph H\Y has independence number at most 4-a. Thus a necessary
condition is

    ceil(y/min(3,r)) + q(h-y,4-a) <= 3

for some integer y in that interval. For r=0 the condition is simply
q(h,4-a)<=3. The replay enumerates the entire interval; it does not infer
the union size from the sum. All these tests are necessary conditions.
They leave exactly twelve catalog representatives, indexed (|U|,id):

    (5,13), (6,33), (6,34), (6,35),
    (7,101), (7,102), (7,103), (7,104), (7,105),
    (8,407), (8,408), (8,409).

## Necessary graph CNFs and exact refutations

q14_three_triangle_cnf.py constructs one finite Boolean formula per case.
Its edge variables represent every pair not fixed by the U representative.
It fixes all edges and nonedges in U, requires degree exactly four on U,
requires degree between four and seven on H, and forbids any triangle
touching U. For each triple in H a variable is equivalent in both
directions to its three edges. Exactly three such triangle variables
must be true, and each vertex of H must lie in at least one of them.
Every five-set is required to contain an edge, enforcing alpha(G)<=4.
All these conditions were proved necessary above, or are definitions.

The only symmetry restriction puts the binary U-neighbor patterns of
successive H-vertices into nondecreasing order. All H-vertices have the
same allowed degree interval and otherwise identical roles. Any putative
graph can therefore be relabeled on H, while keeping U fixed, to meet
this order. The clauses forbid exactly each out-of-order pair of binary
patterns. Hence the symmetry restriction preserves existence.

Cardinality conditions use the previously frozen pure helper
t9_W289_cnf.py. Its auxiliary state s(i,j) means that at least j of the
first i inputs are true. The four defining clauses express exactly
s(i,j) iff s(i-1,j) or (x_i and s(i-1,j-1)), with correct constant
boundary values. The final lower/upper state clauses enforce the stated
integer interval. All auxiliaries can be assigned their defined values
for any satisfying graph; they cannot exclude a legitimate graph.

The twelve supplied .cnf files are regenerated byte-for-byte by replay.
Each supplied .drup file is independently checked by the standalone
integer rup_check.cpp program. For every added clause, negating its
literals must cause a contradiction by unit propagation from already
proved clauses. Deleted clauses are retained, which is sound because
they remain consequences of the original formula. A verified final
empty clause proves UNSAT. Solver outcomes and numerical LP results are
not accepted evidence. All twelve formulas have complete RUP refutations,
so there is no graph satisfying the original hypothesis. This proves
q(14,4)>=4.

## Sharpness, limited to the abstract graph statement

The independently checked witness in ../root/q14_four_triangle_witness.json
starts from the triangle-free thirteen-vertex circulant with steps 1 and 5
and adds an adjacent twin of vertex zero. It has fourteen vertices,
31 edges, independence number exactly four, and exactly four triangles.
The replay checks all triples and all subsets directly. This proves
q(14,4)<=4 and therefore q(14,4)=4 for unrestricted simple graphs.
It does not establish a limit on geometric realizations, the full D4
strategy, or the all-packings upper bound.
