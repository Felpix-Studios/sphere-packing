# The three E61/W282/T12 profiles

This rule excludes all three current minimum profiles:
6^14,5^6,4^2; 7,6^11,5^9,4; and 7^2,6^8,5^12.
The graph has22 vertices,61edges,12triangles, independence number at most5,
and inherited20/21-vertex edge floors48/54.

## The free part is nonempty

For the first two profiles, a degree-four vertex cannot bear a triangle
unless it has free neighbors. Its closed-neighborhood triangle budget is
12-q(17,4)<=1. If the free part were empty, its incidence would be one
and all four neighbors would bear triangles; the one-triangle-neighbor
inequality would require t(w)+4-2<=1, a contradiction.

For the last profile, suppose again that every vertex bears a triangle.
A degree-five vertex has incidence at least2: the general neighborhood
bound h(v)<=C(v)+t(v), with h(v)=5 and C(v)<=12-q(16,4)=3, gives this.
A degree-seven vertex has incidence at least2 because its seven neighbors
have independence number at most5. Every degree-six vertex has incidence
at least1. These lower bounds sum to12*2+2*2+8=36, exactly the total
triangle incidence. Thus the degree-five and degree-seven vertices have
incidence2, and the eight degree-six vertices have incidence1.

At a degree-six incidence-one vertex, C(v)<=12-q(15,4)=5 and h(v)=6.
The one-triangle-neighbor lemma gives t(w)+6-2<=5, so every neighbor
also has incidence1. Therefore the eight degree-six vertices induce a
six-regular graph. For any vertex v in this graph, each of its six
neighbors has at least four neighbors inside N(v): excluding v there is
only one possible neighbor outside N(v). The neighborhood has at least
12edges, contradicting t(v)=1. The verifier additionally checks all105
labeled six-regular graphs on eight vertices, complements of perfect
matchings; each vertex lies in12triangles.

## Complete free-part cover and exact type certificates

The full cover uses the eighth triangle table, which retains the earlier
seeds and adds q(13,3)>=14. Its construction is the same proved free-part
cover in T12_COMPLETE_FREEPART_PROOF.md. Free vertices have ambient degree
four or five, with H-neighbor incidence budgets1 and3. Their induced graph
is triangle-free with independence number at most four, and the complete
catalog has maximum order13. The graph has no K5, using the incidence
caps1,3,4,3 at ambient degrees4,5,6,7.

The exact cover considers1029 catalog graphs, rejects352 with minimum
degree below2, and checks319303 assignments of ambient fours and fives.
Every independent-set H-neighbor union is tested over its entire possible
integer-size interval against the exact triangle lower bound on its
complement. Exactly317945 assignments are excluded, leaving1358 generic
cases. The three ambient profiles admit26,627,and278 cases respectively.

For each admitted case, reconstruct the necessary integer type-population
system using t12_complete_freepart_constraints.py and
catalog_type_constraints_v2.py. These are the previously audited exact
constraints for the vertex's U-neighbor set, ambient degree, triangle
incidence, deleted graph, closed nonneighbors, total populations,
independent subsets, and full allowed union ranges.

There are25,626,and277 exact Farkas certificates, respectively. Every
certificate has nonnegative integer row multipliers, a nonnegative
combined coefficient in every variable, and a strictly negative combined
right side. The verifier recomputes the complete matrix and its hash;
no numerical solver status is accepted.

Each profile leaves only the free-part five-cycle whose five vertices all
have ambient degree five. The previously proved general lemma
C5_T12_FREEPART_PROOF.md excludes this case for every E61/T12 graph of
minimum degree4 and maximum degree7. That proof uses the older sixth-seed
table and remains a valid necessary exclusion here; it is separately
replayed and bound by its own receipt. No SAT trace is needed in this rule.

The complete count is928 exact integer Farkas certificates plus three
applications of the already proved cycle lemma. Together with the empty
free-part argument, no graph case survives. A packing-density improvement
requires the subsequent complete census and outward all-branch assembly.
