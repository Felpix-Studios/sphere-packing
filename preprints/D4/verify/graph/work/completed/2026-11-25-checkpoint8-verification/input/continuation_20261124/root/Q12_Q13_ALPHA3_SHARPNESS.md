# Sharp triangle bounds for twelve and thirteen vertices

Let q(n,a) be the least number of triangles in a simple graph with n
vertices and independence number at most a. The complete lower-bound
proofs and their independent replays establish q(12,3)>=10 and
q(13,3)>=16. Their proof records remain unchanged.

The explicit graphs in `prove_q12_q13_sharp.py` attain both bounds. The
script checks the graphs directly, without relying on the SAT search,
its clauses, its status, or a claimed isomorphism. It counts all edges
and all vertex triples, independently checks the adjacency-matrix trace
identity for triangles, and tests every one of the 4096 and 8192 vertex
subsets for independence. The two graphs have respectively 27 and 31
edges, exactly 10 and 16 triangles, and independence number exactly three.

Consequently q(12,3)=10 and q(13,3)=16. The accompanying receipt binds
the explicit witnesses to the complete lower-bound receipts and their
independent audits. The search logs are retained as discovery provenance;
the searches stopped at a positive witness and are not complete
refutations at these attained triangle counts.

These are sharp limits for the unconditional graph bounds with only n
and alpha specified. They do not prove that a graph is geometrically
realizable by a packing, do not give a packing-density lower bound, and
do not prove optimality of the entire D4 method. Additional degree,
edge-count, induced-subgraph, or geometric restrictions can exclude an
equality witness in a particular branch.
