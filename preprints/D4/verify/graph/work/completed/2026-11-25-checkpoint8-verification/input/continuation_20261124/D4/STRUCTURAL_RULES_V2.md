# Further exact D4 graph exclusions

All graphs below are the marked 22-vertex graphs in the inherited D4
proof. Their independence number is at most five. The exact triangle
induction and geometric hereditary edge floors are unchanged inputs.
Write q(n,a) for the minimum of the verified triangle induction bound
over every allowed edge count on n vertices with independence at most a.

## 1. Vertices whose closed neighborhood avoids every triangle

If a vertex v has degree d, the graph outside N[v] has 21-d vertices and
independence number at most four. Thus T>=q(21-d,4). If equality holds,
every triangle avoids N[v]. In particular v and all its neighbors belong
to the set U of triangle-free vertices. The set U contains only vertices
of ambient degree at most five, since the neighbors of a triangle-free
vertex are independent. Let H be its complement.

Let S contain every vertex for which q(21-d,4)=T. No S vertex is adjacent
to H. If q(h,3)>T, where h is the number of ambient vertices of degree at
least six, then two nonadjacent S vertices are impossible: they would
force alpha(H)<=3, and H contains at least h vertices. Consequently S is
a clique. It is triangle-free, so |S|<=2. A single S vertex requires at
least d+1 vertices in U. If there are two S vertices of degrees d and e,
they are adjacent, and their remaining neighbor sets are disjoint, so
|U|>=d+e. These necessary population inequalities give rule 1.

For example, the T=10 profile 7^4,6^14,4,2^3 has three S vertices,
because q(19,4)=10, and at least 18 H vertices. Since q(14,3)=12>10,
the three degree-two vertices would have to form a triangle in U.

## 2. Triangle-bearing capacity outside an equality clique

Let the h highest-degree vertices form a forced clique K_h. As in the
previous accepted equality-clique rule, this is ensured by the pair
deletion floor whenever the two smallest degrees in the chosen set sum
to more than E-F(20). Let r_i be the exact lower triangle bound in G-v_i.
Suppose

    sum_i r_i + 3 binom(h,3) = h T.

The identity sum_i T(G-v_i)=hT-sum_triangles |triangle intersect K_h|
shows that no triangle may meet the clique except its internal triangles.
Therefore its outside neighborhoods S_i are pairwise disjoint independent
sets of size d_i-h+1. There are f=22-h-sum_i |S_i| other outside vertices.

There are T_out=T-binom(h,3) triangles entirely outside the clique.
The graph outside N[v_i] contains at least q(21-d_i,4) triangles. It
contains none of the clique vertices, so S_i can meet at most

    T_out - q(21-d_i,4)

outside triangles. An independent set cannot contain two vertices of one
triangle. Associate each triangle-bearing vertex in S_i with one triangle
containing it; these choices are distinct. Thus at most the displayed
number of S_i vertices can be triangle-bearing. The total number of
triangle-bearing outside vertices is at most f plus the sum of these
capacities, each also capped by |S_i|. Every outside ambient degree-six
or larger vertex must be triangle-bearing. Comparing the counts proves
rule 2. A negative capacity is already impossible.

For T=8 and four degree-seven anchors, the clique is K4, each S_i has
size four, f=2, T_out=4 and q(14,4)=2. At most ten outside vertices can
be triangle-bearing. This excludes the profile 7^4,6^11,4^7. The same
rule excludes T=11 with five degree-seven anchors, since T_out=1 is
less than q(14,4)=2.

## 3. Four degree-seven anchors with nine triangles

Assume E=61,T=9, exactly four degree-seven vertices and all degrees at
most seven. The four anchors form K4 by F(20)=48. Deleting an anchor
leaves 54 edges on 21 vertices, with at least five triangles; hence each
anchor is in at most four triangles. Three are already internal to K4.
Each anchor has four outside neighbors, so the anchor-outside edge count
is sixteen.

An outside vertex has at most two anchor neighbors: three would create
at least two additional triangles at each of its adjacent anchors. Each
vertex with two anchor neighbors uses the only available extra triangle
incidence at each of those two anchors. Thus such vertices use disjoint
anchor pairs and their number k is at most two.

A vertex of degree at most three cannot be adjacent to an anchor. Its
closed-neighborhood complement contains at least q(18,4)=8 triangles,
so N[v] can meet at most one of the nine triangles, whereas an anchor
already belongs to three K4 triangles. The conclusion is even stronger
for smaller degrees.

A degree-four vertex can be adjacent to at most one anchor, since two
anchors together lie in all four K4 triangles, while q(17,4)=6 permits
its closed neighborhood to meet at most three triangles. Moreover it
cannot be adjacent to any anchor used by a double attachment: that
anchor lies in four triangles, also exceeding three. Thus degree-four
attachments use only the 4-2k remaining anchors, each having four outside
edge slots.

Let b count the outside vertices of degree at least five and c those of
degree four. The total anchor-outside edge count is therefore at most

    b + k + min(c, 4(4-2k)),  for some k in {0,1,2}.

If the maximum of these three integer capacities is less than sixteen,
the profile is impossible. For 7^4,6^13,4,3^4 the capacities are 14,15,15.
No search or solver infeasibility claim is involved in these three rules.
