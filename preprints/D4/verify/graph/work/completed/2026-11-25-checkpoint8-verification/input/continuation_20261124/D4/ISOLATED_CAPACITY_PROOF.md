# Exact allocation around triangle-isolated vertices

This is a further necessary-condition proof for the D4 marked graph. It
uses the inherited triangle table and hereditary edge floors, with no
numerical LP and no SAT inference. The implementation returns no
exclusion outside its stated scope of at most ten potential triangle-free
vertices.

Let U be the vertices in no triangle and H the vertices in at least one.
Every U vertex has ambient degree at most five. As in structural rule 1,
if q(21-d,4)=T, a degree-d vertex and all its neighbors belong to U; call
these vertices S. If q(h_min,3)>T, where h_min is the number of ambient
degree-at-least-six vertices, then S is a clique. Since it is also
triangle-free, it has at most two vertices. The cases with more than two
vertices, or a degree-zero member of a two-vertex clique, are impossible
immediately.

## The stronger triangle-bearing neighborhood inequality

For u in U, put k=|N(u) intersect H|. This neighborhood is independent:
an edge within it would make a triangle through u. All its k vertices
are triangle-bearing, and no triangle contains two of them. Therefore
at least k distinct triangles meet N(u) intersect H.

The triangles entirely in H minus this neighborhood are disjoint from
those k triangles. This remaining graph has independence number at most
four, because u is nonadjacent to it. If some s in S is nonadjacent to u,
its independence number is at most three, because both s and u can be
adjoined to any independent set there. Thus, with h=|H|,

    T >= k + q(h-k,4),

and, whenever u misses an anchor s,

    T >= k + q(h-k,3).

These inequalities are stronger than bounding only the number of H
nonneighbors. For h=15,k=3, the latter lower bound is 3+6=9. For
h=16,k=4 it is 4+6=10, excluding both cases when T=8.

## Exhaustive integer allocation

The proof enumerates every possible size and degree multiset of U,
including all S vertices. When |S|=1, exactly d of the remaining U
vertices are its neighbors; call them leaves. When |S|=2, their ambient
degrees d,e require d+e-2 distinct leaves outside the anchor edge. Their
two leaf sets are disjoint because U is triangle-free. Every such leaf
has at least one U edge. Every other U vertex has no anchor edges.

For a proposed U degree multiset, a finite dynamic program allocates the
required number of leaves. For each vertex of degree b it considers
every possible H degree k from zero through b for a nonleaf, or through
b-1 for a leaf. It keeps only values satisfying the proved inequality.
For one anchor, a leaf uses alpha=4 and a nonleaf alpha=3. For two
anchors, every outside U vertex misses at least one anchor and uses
alpha=3. The state records only the number of leaves and the total H-U
edge count. Merging states with the same two integers is a relaxation:
all future tests depend only on these values, so it cannot discard an
actual graph allocation.

The particular partition of the leaves between two anchors is not
tested. This omission only enlarges the relaxation. Similarly the
program need not construct the remaining U edges or any H graph.

If c is the H-U edge total and D_U the ambient degree sum on U, then
E(U)=(D_U-c)/2 and E(H)=E-E(U)-c. The first must be an integer, at least
the fixed star/double-star edge count and the inherited floor F(|U|).
It is at most floor(|U|^2/4), since U is triangle-free (Mantel's bound).
The second obeys its inherited floor and the exact triangle table with
alpha=4, since any anchor is nonadjacent to all of H.

Every graph under consideration induces one of these U multisets and
one of these integer states. Only if all states fail a necessary test
does the implementation exclude the degree profile. A surviving state
is an unresolved relaxation, with no assertion of graph existence.

The resulting exclusions enter the same complete inclusive native
degree census and the same outward 17-branch global reassembly.
