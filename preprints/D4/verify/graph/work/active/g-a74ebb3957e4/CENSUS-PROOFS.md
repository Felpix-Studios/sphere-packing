# Written proofs for the 22-near graph census

This file collects, for the census of Section 5 of the paper, the written argument behind every step the computation uses: the triangle table, the generation of (E,W,T) contexts, the native degree enumerator, and the 20 census rules that the bound needs. Paths below are relative to `verify/graph/work/`. Write `C = completed/2026-11-25-checkpoint8-verification/input/continuation_20261124/D4` and `O = completed/2026-11-25-checkpoint8-verification/input/optimization_20261124/D4`.

## Setting

A *near graph* G has n = 22 vertices, independence number at most 5, and at least f(k) edges on every induced subgraph with k vertices, where f(k) = max(0, ceil(k(k-8)/(8 s(s+b)))) with s = 1 - 2/2.0161^2 and b = 737/1000 (paper, Lemma 4.2). So f(20), f(21), f(22) = 48, 54, 61. E, W, T are its numbers of edges, wedges (sum of C(d,2) over vertices) and triangles; N1 = 20E - W + T >= 696 (Zykov). The payment is pay = m(N1 - 696) + e(E - 38) + wW + tT with four positive rationals (stored in `C/../../d4/fresh/result.json`, field `weights`). The census must show pay >= pi* = pay(61,285,13) for every near graph except the 23 profiles excluded in the paper. Every rule below is a necessary condition on near graphs; it is applied to a degree profile (E, W, T; d_1 >= ... >= d_22), and a profile is discarded when a necessary condition fails. A surviving profile need not be realizable.

Facts used repeatedly.

- (F1) Deleting a set S of k vertices removes sum_{v in S} d_v - e(S) edges, and the rest is a near-graph-type subgraph on 22-k vertices, so e(S) >= sum_S d_v - E + f(22-k). If S is independent, sum_S d_v <= E - f(22-k).
- (F2) If I is independent, the vertices outside I with no neighbour in I span a graph of independence at most 5 - |I|.
- (F3) For every graph, sum_v T(G - v) = (n-3)T, sum_v (number of triangles through v) = 3T, and sum_v (e(G - N[v]) + d_v^2) = nE + 3T. The last holds because an edge xy is counted in e(G - N[v]) for exactly n - d_x - d_y + t(xy) vertices v, where t(xy) is the number of triangles on xy.
- (F4) Triangles through v are the edges inside N(v); N(v) has independence at most alpha(G).

## 1. The triangle table

For n <= 22 and alpha <= 5, `L(n, alpha, e)` is a lower bound for the number of triangles of a graph with n vertices, independence number at most alpha and exactly e edges. It is computed in increasing n by `census.Triangles` (`O/source/work/active/g-be7e8e1fddc7/d4/census.py`) and, independently, by `independent_triangles.py` and `independent_seeded_triangles.py` (`C/../root`, `O/../optimization_20261124/root`). Package step 9 shows that both give the same table.

Proof of soundness. Fix G with n vertices, alpha(G) <= alpha, e edges and T triangles.

1. Least and greatest edge counts. By Turán's theorem applied to the complement, e >= B(n, alpha) := sum of C(p_i, 2) over the balanced partition of n into alpha parts, with equality only for the disjoint union of alpha balanced cliques, which has sum C(p_i, 3) triangles. For e = C(n,2) the graph is complete and T = C(n,3).
2. Ramsey cap. Let c(1) = 2 and c(alpha) = (1 + alpha + c(alpha-1)) minus 1 if alpha(1 + alpha + c(alpha-1)) is odd. A triangle-free graph with independence at most alpha has at most c(alpha) vertices: each neighbourhood is independent, so has at most alpha vertices, and the non-neighbourhood of a vertex has independence at most alpha-1; equality throughout forces an alpha-regular graph on 1 + alpha + c(alpha-1) vertices, impossible when that product is odd. Deleting one vertex from each triangle leaves a triangle-free graph with at least n - T vertices, so T >= n - c(alpha).
3. Vertex options. For a vertex v of degree d: T(G - v) >= L(n-1, alpha, e-d) ("removed"); the triangles through v number at least B(d, alpha) by (F4) and step 1 ("through"); and G - N[v] has n-1-d vertices, independence at most alpha-1 by (F2), and at most T - (triangles through v) triangles, so its edge count is at least the least e' with L(n-1-d, alpha-1, e') <= T - B(d, alpha) ("neighbours", stored as the cumulative minima `edge`). A degree is allowed only if removed + through <= T and the neighbour bound is at most C(n-1-d, 2).
4. Budgets. By (F3), sum_v removed(d_v) <= (n-3)T and sum_v (neighbours(d_v) + d_v^2) <= nE + 3T. For a cost c(d) defined on the allowed degrees, sum_v c(d_v) with sum_v d_v = 2e is at least n times the lower convex envelope of c at 2e/n, rounded up (Jensen); `mincost` computes exactly this and returns "infeasible" if 2e/n lies outside the allowed degrees.
5. The table entry is the least T in [max(0, n - c(alpha)), C(n,3)] that passes both budget tests. Every true triangle count passes them, and passing is monotone in T (options only grow with T), so binary search returns a valid lower bound.

Seeds. A seeded table also imposes L(n, alpha, e) >= s for a seed q(n, alpha) >= s and reruns the induction. Every seed is refuted below its value by package step 21 (fresh CNF, CaDiCaL, drat-trim); step 9 rebuilds each table from its seeds alone. The ninth table (seeds q(9,2)>=13, q(10,3)>=4, q(13,3)>=15, q(14,4)>=4, q(15,4)>=7, q(16,4)>=6) is the census table. Rules proved with the sixth to eighth tables use weaker seeds; each of those tables is pointwise at most the ninth (asserted by the census producer before it switches tables), so their entries are valid too. Written proofs of the seeds are in `C/SMALL_TRIANGLE_SEED_PROOF.md`, `C/Q14_FOUR_TRIANGLES_PROOF.md`, `C/Q15_SEVEN_TRIANGLES_PROOF.md`, `C/Q13_ALPHA3_THIRTEEN_SEED_PROOF.md` and `C/../root/Q*.md`; the SAT check supersedes them.

## 2. Contexts (E, W, T)

`graph22_v32_census.py` (`C`) writes one line per (E, W) to `rows.txt`; package step 24 regenerates the file byte for byte.

- E runs from f(22) = 61 to C(22,2), and stops once (E - 38) e exceeds the cutoff, since every other term of pay is nonnegative.
- W runs from the least sum of C(d,2) with sum d = 2E (balanced degrees) to `wcap(E)`. `wcap` takes the smaller of two upper bounds. (i) By (F1) with S the k largest degrees, the k-th largest degree is at most (E + C(k,2) - f(22-k))/k; the largest sum of C(d,2) under these caps is attained greedily. (ii) For each split value it checks, for every degree 0 <= d <= top, the polynomial inequality (d+1)(c + l d - d(d-1)) + i >= 0 with i >= 0; summing c + l d_v - d_v(d_v - 1) >= -i/(d_v + 1) over v and using Caro and Wei, sum 1/(d_v+1) <= alpha(G) <= 5, gives 2W <= 22c + 2El + 5i.
- T runs from max(0, 696 - 20E + W) (that is, N1 >= 696) to min(W/3, C(22,3) - 20E + W, (cutoff - pay(E,W,0))/(m + t)): each triangle contains three wedges, N1 <= C(22,3), and pay is increasing in T.
- A context is dropped if the budget test of Section 1, step 4, fails for n = 22 at the largest T, with the costs removed, max(neighbours, f(21-d)) and through; the three budgets are 19T, 20E - 2W + 3T (from (F3) with sum d^2 = 2W + 2E) and 3T. All costs and budgets are monotone in T, so the test at the largest T is the weakest.

## 3. The native enumerator

`d4/fresh/degrees22.cpp` reads `rows.txt` and lists every nonincreasing degree sequence d_1 >= ... >= d_22 with sum 2E and sum C(d,2) = W that passes the tests below; package step 24 recompiles it and reproduces the transcript byte for byte. Each test is a necessary condition.

- Degree caps: d_1 <= top = min(21, E - f(21)), since deleting a vertex leaves at least f(21) edges; and by (F1) with S the first k vertices, d_1 + ... + d_k <= E - f(22-k) + C(k,2).
- Moments: for the remaining degrees with fixed sum, sum C(d,2) is at least its balanced value and at most the value with as many degrees equal to the cap as possible; sum 1/(d+1) is at least its balanced value and the total must stay at most 5 (Caro and Wei). The reciprocals are scaled by lcm(1, ..., 23), so this arithmetic is exact.
- Costs: the per-degree costs of Section 2 must fit the three budgets.
- Pair forcing: for vertices u, v and growing sets S containing both, (F1) gives e(S) >= sum_S d - E + f(22-|S|); if this exceeds C(|S|,2) the sequence is impossible, and if it equals C(|S|,2) then S is a clique, so uv is an edge.
- Degree propagation: a vertex whose forced edges already reach its degree has no further edges; one whose possible edges are exactly what its degree needs has all of them.
- Subset capacity: the same bound with forbidden pairs removed from C(|S|,2); equality forces every other pair in S.
- Forced triangles: every triangle of forced edges is a triangle of G; their count times three is at most 3T.

## 4. The 20 census rules

The census applies 49 rules in a fixed order and records the first that excludes a (profile, T) case; package step 8 shows that 29 can be switched off without changing the 23 survivors below pi* or the 5 ties. The 20 that remain, with their proofs:

| Rule | Statement and proof | Computation checked by |
|---|---|---|
| anchor_clique | Section 4.1 below. | integer test in `O/graph_frontier.py`, rerun in steps 4, 7, 8 |
| induced_or_class | Section 4.2 below. | `O/graph_frontier.py`, `class_rules.py`; steps 4, 7, 8 |
| budget | Section 4.3 below. | steps 4, 7, 8 |
| unrestricted_q22_eleven_triangles | `C/Q22_ALPHA5_ELEVEN_TRIANGLES_PROOF.md` (every near graph has T >= 11). | step 25 |
| T12_K4_direct | `C/T12_K4_DIRECT_PROOF.md` | step 25 |
| T13_K4_attachments | `C/T13_K4_ATTACHMENTS_PROOF.md` | step 25 |
| seeded_structural | `C/STRUCTURAL_RULES_V2.md`, sections 1 and 2; the rule is the same code with the ninth table, and the proof uses only that the table entries are valid lower bounds. | steps 4, 7, 8 |
| seeded_allocation | `C/ISOLATED_CAPACITY_PROOF.md`; same remark. | steps 4, 7, 8 |
| E61_T11_freepart | `C/E61_T11_FREEPART_PROOF.md`, with `C/FREEPART_PROOF.md` and `C/TRIANGLE_FREE_CATALOG_PROOF.md` | step 25 |
| E62_T11_freepart | `C/E62_T11_FREEPART_PROOF.md` | step 25 |
| E62_T12_eight_fours | `C/E62_T12_EIGHT_FOURS_PROOF.md` | step 25 |
| T12_W282_all_profiles | `C/T12_W282_SEED8_PROOF.md`, `C/T12_COMPLETE_FREEPART_PROOF.md` | step 25 |
| T12_W283_all_profiles | `C/T12_W283_TYPE_REDUCTION.md`, `C/C5_T12_FREEPART_PROOF.md` | step 25 |
| T12_frontier | `C/T12_FRONTIER_PROOF.md` | step 25 |
| T12_next_frontier | `C/T12_COMPLETE_FREEPART_PROOF.md` | step 25 |
| T12_three_anchor_W286 | `C/T12_THREE_ANCHOR_W286_PROOF.md` | step 25 |
| T13_W288_easy | `C/T13_W288_EASY_PROFILES.md` | step 25 |
| T13_W288_typed | `C/T13_W288_TYPED_PROOF.md`, `C/T13_W288_THREE_FOURS_PROOF.md`, `C/T13_W288_RESIDUAL_ONE_TRIANGLE_PROOF.md` | step 25 |
| T13_W289_freepart | `C/T13_W289_FREEPART_PROOF.md` | step 25 |
| T14_W293_freepart | `C/T14_W293_FREEPART_PROOF.md` | step 25 |

The free-part rules share three lemmas: `C/TRIANGLE_ONE_NEIGHBOR_PROOF.md` (a bearing neighbour of a saturated free vertex lies in exactly one triangle), `C/TRIANGLE_INCIDENCE_PROOF.md` (the free-neighbour inequality and the union test ceil(y/min(3,r)) + q(h-y, 5-a) <= T) and `C/FREEPART_PROOF.md` (types, rows of the integer systems, and integer Farkas certificates). A rule's computation is an exact replay: the producer rebuilds each cover and matrix and checks each integer vector y >= 0 with yA >= 0 and y.b < 0, and checks each relabelling map; SAT cases are rechecked by drat-trim.

### 4.1 anchor_clique

Let a and b be degrees present in the profile, A a vertex of degree a, and B the set of the other vertices of degree b (width w = n_b - [a = b]). If a + b + f(20) - E >= 1, then by (F1) with |S| = 2 every pair (A, x), x in B, is an edge. If moreover 2b + f(20) - E >= 1 or a + 2b + f(19) - E >= 3, every pair inside B is an edge (directly, or because every triple {A, x, y} with x, y in B is a triangle), so B is a clique. Each x in B then has at most b - w neighbours outside B and A, and A has at most a - w neighbours outside B. If either is negative, contradiction. Otherwise take a third degree c != b with a + b + c + f(19) - E >= 2: every triple {A, x, z} (x in B, z of degree c) has at least two edges. A is adjacent to at most a - w of the n_c - [a = c] vertices z, and every z not adjacent to A must be adjacent to every x in B. If the number of such z, at least (n_c - [a = c]) - (a - w), exceeds b - w, a vertex of B has too many neighbours.

### 4.2 induced_or_class

A case (profile, T) is excluded when T is below the largest of three lower bounds.

1. Induced bound. Let H be the m vertices of largest degree. If, for some k, E minus the sum of the k smallest degrees in H is below f(22-k), then H has no independent k-set by (F1), so alpha(H) <= k-1. Also e(H) >= sum_H d - E (edges leaving H number at most E - e(H)), e(H) >= B(m, alpha(H)) and e(H) <= min(C(m,2), sum_H d / 2, E). So T >= T(H) >= min over that range of L(m, alpha(H), e(H)).
2. Class bound (`class_rules.triangle_bound`). For a degree class of size w, every triple of it has at least 3d + f(19) - E edges by (F1). If this is at least 3 the class is a clique; if it is 2 the missing pairs form a matching, which destroys at most floor(w/2)(w-2) triples. Classes are disjoint, so their triangles add. With an anchor class (degree a, size n_a) that is a clique (2a + f(20) - E >= 1, or n_a >= 3 and 3a + f(19) - E >= 3) and another class (degree d, size w) with 2a + d + f(19) - E >= 2, every vertex of the other class misses at most one anchor. If F of them see all anchors and w - F miss one, the anchors and these vertices span C(n_a,3) + F C(n_a,2) + (w-F) C(n_a - 1, 2) triangles. If also a + 2d + f(19) - E >= 1, the vertices missed by one anchor form a clique (any two of them with that anchor form a triple with an edge), and every other anchor sees all of them; a set of size k missed by one anchor adds C(k,3) + (n_a - 1) C(k,2) triangles. This is convex in k, so the balanced split of w - F among the anchors is the least, and it is excluded when an anchor would need more than a - n_a + 1 neighbours in the class. The rule takes the least over F. With the same hypothesis a + 2d + f(19) - E >= 1, the at least w - a class vertices missed by one anchor form a clique, giving C(w - a, 3) triangles.
3. Deletion amplification (`graph_frontier.deletion_amplified_bound`). For any vertex set H, sum_{v in H} T(G - v) = |H| T - sum over triangles of their intersection with H <= |H| T - 3T(H). With T(G - v) >= L(21, 5, E - d_v) and T(H) >= the least L(m, alpha(H), e(H)) over f(m) <= e(H) and sum_H d - E + f(22-m) <= e(H) <= E - f(22-m) (from (F1) applied to the complement of H), this gives T >= ceil((sum_H L(21, 5, E - d_v) + 3 T_H)/|H|).

### 4.3 budget

For the exact degree sequence and exact T, every degree must be allowed by the table options at (22, 5, E, T), and the three sums of Section 1, step 4 (removed, max(neighbours, f(21-d)), through) must be at most 19T, 20E - 2W + 3T and 3T. These are (F3) with the bounds of Section 1, step 3, and (F1) for e(G - N[v]) >= f(21 - d_v).
