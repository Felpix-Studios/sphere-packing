# A neighbor-incidence bound at a vertex lying in one triangle

In any finite simple graph let H be the set of vertices lying in a
triangle. Suppose t(v)=1, let h(v)=|N(v) intersect H|, and let w be a
triangle-bearing neighbor of v. If C(v) counts all triangles meeting
the closed neighborhood N[v], then

    t(w) + h(v) - 2 <= C(v).

Write the unique triangle at v as vab. If w is a or b, each of the
other h(v)-2 triangle-bearing neighbors of v belongs to some triangle
not through w. Indeed, a triangle containing both w and such a neighbor
z would make wz an edge, creating the forbidden second triangle vwz.
These chosen triangles are distinct: two such neighbors in one triangle
would be adjacent and create another triangle at v. Thus they contribute
h(v)-2 triangles in addition to the t(w) triangles through w.

If w is neither a nor b, the triangle vab is not through w. For each of
the other h(v)-3 bearing neighbors, choose a triangle through that
neighbor. The same adjacency argument shows that these triangles are
distinct, are not through w, and are not vab. Together with vab they
again supply h(v)-2 triangles outside the t(w) triangles through w.

Every counted triangle meets N[v], proving the bound. In the packing
graph application, C(v)<=T-q(21-d(v),4), because the closed nonneighbors
have independence number at most four. This gives the useful inequality

    t(w) <= T-q(21-d(v),4)-h(v)+2.

The proof is the injection above. As an independent implementation
control, the supplied exact C++ program checks the inequality in every
labeled graph on six vertices, computing actual triangle sets and actual
closed-neighborhood triangle unions directly. No solver is used.
