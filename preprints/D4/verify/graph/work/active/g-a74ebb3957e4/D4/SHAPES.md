# Free-part shape groups and upper capacities

Scope: E=61, W=286, T=13, 22 vertices, independence at most five, inherited edge floor 48 on every induced 20-vertex set. The possible ambient degrees are 4 through 7. `w286-shapes.json` groups every seed11 free-part assignment by catalog shape and records which are actually excluded, not just relabeled. The empty free part and K2 are handled separately.

## A local incidence capacity

Let a bearing vertex v lie in exactly one triangle, and let h be the number of its bearing neighbors. Their induced graph has exactly one edge, because all nonbearing neighbors are triangle-free. Triangle sets of nonadjacent neighbors are disjoint. Only the endpoints of that one edge can share triangles. If k bearing neighbors have incidence at least t>=2, at least h-1 triangles meet the closed neighborhood when k=0, at least t+h-2 when k=1, and at least t(k-1)+h-k when k>=2. To see the last two bounds, sum the given incidence minima and subtract at most the smaller of the two endpoint minima: the union at the endpoints has size at least the larger minimum. Minimize over the location of the unique edge. This lower count is compared with C(d)=13-q(21-d,4). `shape_caps.py` verifies all 165 small arithmetic cases by checking every position of the edge.

For a population type with one incident triangle, the formula gives an upper number b of bearing neighbors of incidence at least t. For each type, the sum of its corresponding incident edge-flow counts is at most b times its population. The retained flow matrix is unchanged except for appending these necessary rows. The result still requires a checked exact Farkas multiplier for each excluded representative.

## Free stars with three or four leaves

The entire free part is a star. Each leaf must be a five: a free four of internal degree one would need three bearing neighbors in its incidence budget of two. Each free five leaf sees four bearing vertices, all of triangle incidence one by saturation of C(5)=4. Write Y for their union. The center's H-neighbors Z are disjoint from Y, since otherwise the center and a leaf would be in a triangle. Their total incidence is at most the center's budget C(d). Outside Y and Z, every bearing vertex must have a neighbor in each leaf's H-neighborhood: the free five's five independent neighbors dominate the graph.

For four leaves, the complement of Y in H is a clique because the leaves are independent. It has size at most four: all individual triangle incidences are at most five from the closed-neighborhood and vertex-deletion bounds. All vertices in Y have incidence one. The total incidence is at most 17+4*4=33, below 39.

For three leaves, H has size 18 and the complement of Y has independence at most two. If |Y|<=9, q(9,2)=13 already consumes all triangles outside Y, but there is a triangle meeting Y. Thus |Y| is 10, 11 or 12. The total H incidence is 39. Subtract |Y|, the center's H-neighbor budget, and a base budget of three per H-vertex outside Y and Z. The remaining incidence surplus required is at least six for either center degree.

Each leaf contributes four incidences to Y, so the number of duplicate attachments is 12-|Y|. A bearing vertex w outside Y and Z with incidence at least four must touch a multiply attached vertex from each leaf's attachment set. Indeed, a singly attached vertex has incidence one, degree at most six, and at least d-1 bearing neighbors, so the local capacity at threshold four is zero. If there is only one duplicate, there is only one double vertex and it misses one leaf, so no surplus is possible. With two duplicates there are just two options:

- A triple vertex covers all three leaves. It must be adjacent to every high-incidence vertex outside Y and Z. At degree five it can serve at most two incidence-four vertices. At degree six it can serve at most two vertices of incidence at least four and their incidences are at most five. The surplus is at most four.
- Two double vertices must together cover the three leaves or there is no surplus. Every high vertex outside Y and Z must touch both doubles and has incidence at most four. Only degree-six doubles can serve such vertices, with capacity two each. The surplus is at most two.

Each case contradicts the required surplus. This includes two-anchor representative 4, where the exact current matrix relaxation did not yield a Farkas certificate. No SAT search or unproved seed is needed for these star exclusions.
