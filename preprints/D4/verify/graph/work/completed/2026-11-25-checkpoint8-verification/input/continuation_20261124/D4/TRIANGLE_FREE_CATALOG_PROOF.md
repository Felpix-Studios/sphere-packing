# Exact finite triangle-free graph cover through nine vertices

The file triangle_free_catalog.json contains a complete cover of all simple triangle-free graphs on at most nine vertices, up to explicitly verified relabeling. No externally supplied graph classification is assumed.

At order zero the catalog consists of the empty graph. Inductively, for every representative on n-1 vertices, enumerate every independent subset S of its vertices and add a new vertex adjacent exactly to S. These are precisely the triangle-free one-vertex extensions: a triangle through the new vertex would be an edge inside S, and old triangles have already been excluded. Every triangle-free n-vertex graph occurs up to relabeling in this process by deleting any vertex and applying the induction hypothesis to the remainder.

For every such extension, the catalog stores the index of a representative at order n and an explicit permutation of the n vertices. The verifier checks that the permutation is bijective and maps every adjacency exactly. It also checks that every possible independent S at every parent is represented exactly once, and that every stored graph is simple and triangle-free. Graphs that happen to be duplicates would only enlarge the cover; no assertion of canonical uniqueness is needed for completeness.

The representative counts at orders zero through nine are 1,1,2,3,7,14,38,107,410,1897. There are 29751 checked augmentation maps in total. A graph package was used only to discover the permutations; triangle_free_catalog_verify.py verifies the entire cover using Python integers and finite sets, without that package.

For an application with prescribed ambient degrees, every assignment of degree classes to a representative's vertices must additionally be covered. The profile producer does this explicitly using combinations of vertex subsets. Degree-three vertices known to have no neighbors outside the free part are permitted only at catalog vertices of free degree three. Any surviving colored cases are further reduced only by explicit degree-preserving permutations that are checked separately.
