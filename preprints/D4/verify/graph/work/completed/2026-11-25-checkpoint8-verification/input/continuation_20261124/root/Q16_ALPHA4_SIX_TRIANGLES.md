# Six triangles are forced on sixteen vertices with independence number at most four

Let G be a simple graph on sixteen vertices with independence number at most
four. The independently replayed triangle induction, with the already proved
seed q(10,3) ≥ 4, gives q(11,3) ≥ 6.

Suppose G has at most five triangles. At most fifteen vertices can belong to
these triangles, so some vertex v belongs to none. Its open neighborhood is
independent: an edge within the neighborhood would form a triangle with v.
Thus v has at most four neighbors. The induced graph outside the closed
neighborhood N[v] has at least eleven vertices and independence number at most
three, because an independent four-set there together with v would violate
the independence bound of G. Any eleven of these vertices therefore contain
at least six triangles, contradicting the assumption on G.

Consequently q(16,4) ≥ 6. This proves a universal lower bound; no claim that
six is achievable, or that the lower bound is sharp, is made. This lemma does
not itself give a packing density ceiling. It may be used as a seed in the
already verified finite graph induction, followed by the complete global
branch assembly.

The proof uses no graph enumeration or numerical infeasibility claim. A
previous inconclusive SAT search for a five-triangle example is irrelevant
to this argument and is retained only as research history.
