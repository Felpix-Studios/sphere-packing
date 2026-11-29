# Excluding every E61,T12 graph whose free part is a degree-five C5

Assume22 vertices,61 edges, independence number at most five, exactly12
triangles, degrees in[4,7], and free set U equal to a five-cycle whose
five vertices all have ambient degree five. Let H be its17-vertex
complement. Each u in U has exactly three H neighbors. The complement
of N[u] gives a triangle-incidence budget12-q(16,4)=3, so every one of
those H neighbors has triangle incidence exactly one.

Let B be the vertices of H having a U neighbor, and A=H minus B. Every
vertex of B has incidence one. Its U-neighborhood is independent in C5,
so it has size one or two. An adjacent pair in U has no common H
neighbor. A nonadjacent pair has at most one common H neighbor: with
two common neighbors the union of their three-element H-neighborhoods
would have at most four vertices. If the union had four, at least two
triangles would meet it and its13-vertex complement of independence
number at most three would contribute at least11 more. If it had at
most three, the complement would contain14 vertices of independence
number at most three and at least14 triangles. Both contradict T=12.

There are only five independent pairs in the cycle. Thus at most five
vertices of B can have two U neighbors, and fifteen U-to-H incidences
give |B|>=15-5=10.

All H triangle incidences are at most four. At degrees four and five,
the closed-neighborhood complement gives upper bounds one and three.
At degrees six and seven, deleting the vertex leaves55 and54 edges on
21 vertices, with triangle floors eight and nine; the incidence upper
bounds are four and three. Only degree six can attain incidence four.

If |B|>=11, total triangle incidence would be at most
|B|+4(17-|B|)<=35, below36. Hence |B|=10 and |A|=7. The vertices in A
have total incidence26. Since four vertices of incidence four and three
of incidence at most three contribute at most25, at least five vertices
in A must have degree six and triangle incidence four.

Apply the general one-triangle neighbor lemma in
TRIANGLE_ONE_NEIGHBOR_PROOF.md to v in B. Its U-degree is at most two,
so its H-degree is at least d(v)-2. At ambient degree four, five and six,
its closed-neighborhood triangle budgets are one, three and five.
Every bearing neighbor w therefore satisfies respectively

    t(w)<=1, t(w)<=2, or t(w)<=3.

A degree-seven vertex cannot belong to B, since its neighborhood
independence bound requires triangle incidence at least two. Thus no
vertex of B can be adjacent to a degree-six, incidence-four vertex of A.

Each of the at least five such vertices of A has no U neighbor by the
definition of A, and no B neighbor by the preceding inequality. Its six
neighbors all lie among the other six vertices of A. These at least five
vertices consequently form a K5, so each belongs to at least six
triangles. That contradicts its incidence four.

This excludes the stated free-part case independently of the ambient
degree multiset within[4,7]. In particular it closes both graph cases
left by the exact W283 type reduction. The earlier bounded SAT searches
are not required for this conclusion.
