# D4 v36: rule-by-rule audit of the 22-near graph census

This is the audit record of 26 November 2026, copied from the research tree. The written proofs it refers to are indexed in [CENSUS-PROOFS.md](CENSUS-PROOFS.md).

The v36 bound needs one census fact. Every graph that can occur at entry 22 of the M=26 compact prefix has payment at least the (61,285,13) price, except for the 23 profiles that the v36 receipts exclude. This page records which census rules that fact depends on, and how each rule was checked. The audit took place on November 26.

Scope. The graph has 22 vertices, the near neighbours at distance at most 2.0161. Its edges are pairs with nonnegative cosine. The facts used are: independence number at most 5 (at most n+1 vectors in R^n have pairwise negative inner products); the hereditary edge floors f(n) = max(0, ceil(n(n-8)/8 / (s(s+b)))) with s = 1-2/2.0161² and b = 737/1000, giving f(20), f(21), f(22) = 48, 54, 61; and N1 >= 696, Zykov's bound for the K6-free complement. The auditor rederived all three. Price is linear in (E,W,T) with positive coefficients on N1-696, E-38, W and T.

## Which rules matter

[`check_d4_census_rules.py`](check_d4_census_rules.py) reruns the classification over the accepted native transcript with 29 of the 49 rule slots switched to `False`. The survivors priced strictly below the v36 target are still exactly the 23 profiles in `D4/reconstruction.json`, and 5 survivors tie the target (exit 0, 3 s). Dropping `seeded_allocation` or `T12_frontier` as well makes it fail, with 25 and 33 survivors. So only the 20 kept slots can affect v36.

The counts below are over the 4,417 cases priced below the target that the census excludes. "First" counts the cases this rule decides in census order. "Any" counts the cases where it fires at all. "Sole" counts the cases where no other rule fires.

## Infrastructure (checked line by line)

| Item | What it proves | Check |
|---|---|---|
| Triangle induction (`independent_triangles.py`, `census.Triangles`) | Lower bound q(n,a,e) on triangles, from vertex deletion, the nonneighbour identity Σ(e(non-N(v))+d²) = nE+3T, the Turán neighbourhood bound, the two-support convex relaxation and the Ramsey cap n-T <= cap(a). Binary search is valid because feasibility is monotone in t. | Proof checked. |
| Seeds injected into tables v9/v10/seed11: q(9,2)>=13, q(10,3)>=4, q(11,3)>=7, q(12,3)>=10, q(13,3)>=15 and 16, q(14,4)>=4, q(15,4)>=7, q(16,4)>=6 | Base facts for the induction. Seeds 1 to 6 enter only as q(10,3)>=4, q(14,4)>=4, q(15,4)>=7 and q(16,4)>=6; the weaker seeds 2, 3 and 5 are superseded. | [`check_d4_seeds.py`](check_d4_seeds.py) builds its own CNF: no independent (a+1)-set, at most q-1 triangle indicators, and a sound adjacent-row lex symmetry break. All nine claims are UNSAT under cadical and drat-trim prints `s VERIFIED`, exit 0, in at most 280 s each. Sharp controls at q(9,2)=13, q(10,3)=4, q(11,3)=7 and q(14,4)=4 are SAT. The derived floors q(16,4)>=9 and q(17,4)>=11 that the hand proofs use also verify; in fact q(16,4)>=10. No seed now rests on an unchecked infeasibility. |
| Context generation (E range, wedge ceiling `wcap`, T range) | E >= f(22) = 61. The price exceeds (E-38)·mixed. The top-k degree caps majorize. Caro-Wei gives Σ1/(d+1) <= 5, with a pointwise-checked polynomial multiplier. T <= W/3. The T cap comes from the cutoff. Induction budgets are taken at the largest T. | Proof checked. |
| Native enumerator `degrees22.cpp` (1,514 rejections) | Pair-forcing deficits, degree propagation, subset edge capacity, forced-triangle count <= 3T and moment and Caro-Wei pruning. Every cost is taken at the largest allowed T, so the test is never stronger than needed. | Proof checked. |
| Triangle-free alpha<=4 catalog (1,029 graphs, 10,089 maps) | Complete list of possible free parts. | The producer verifier checks every one-vertex extension against stored isomorphisms. [`check_d4_catalog.py`](check_d4_catalog.py) shares no code and ignores the stored maps. It regenerates all 10,089 admissible extensions, finds an isomorphism to a listed graph by its own search, and checks that the listed graphs are pairwise non-isomorphic (exit 0, 20 s). It rejects the catalog with one graph removed. |
| Free-part cover enumerator | All degree assignments and union tests per profile. | Two implementations: `t13_W287_freepart_cover.cover` and `audit_d4_t13_W287_reduction.full_cover`. They import no common module. Both read the catalog JSON, now independently verified. They are close transcriptions of one algorithm, not independent derivations. `w286_batch.prepare` compares the whole case lists by SHA-256 of their canonical JSON and the full count dictionaries, not counts alone. The auditor read both and checked them against the union-test proof. |
| Shared lemmas: free-neighbour inequality t(v) >= d-T-t+L; one-triangle neighbour bound; union test ceil(y/min(3,r)) + q(h-y,5-a) <= T; type-system rows (T12_FRONTIER_PROOF) | Used by all free-part rules and by the v36 exclusions. | Proofs checked. |
| SAT refutations inside the census (501) | Used by seeds 7-9 and two rules. | All recheck with drat-trim (research-tree script `check_d4_drat_cross.py`, not shipped). In this package, `check_d4_census_rule_proofs.py` refutes the formulas of the two kept rules that use SAT afresh, and `check_d4_seeds.py` the seeds. |

## The 20 rule slots kept

| Rule | First / any / sole | Written proof | Status |
|---|---:|---|---|
| anchor_clique | 140/140/0 | docstring | Proof checked: forced clique and the third-class edge count. |
| induced_or_class | 3914/4054/45 | D4_REPORT (amplification), class_rules | Proof checked: induced alpha bound, class triangle bound, Σ T(G-v) <= hT-3T(H). |
| budget | 0/4153/0 | induction | Proof checked: the same three sums as the induction, at n=22. |
| unrestricted_q22_eleven_triangles (T<=10) | 132/3517/4 | Q22_ALPHA5_ELEVEN_TRIANGLES_PROOF | Proof checked line by line. The code scope (T<=10) equals the theorem. |
| T12_K4_direct | 3/8/3 | T12_K4_DIRECT_PROOF | Proof checked. The code scope equals the hypotheses. |
| T13_K4_attachments | 3/3/3 | T13_K4_ATTACHMENTS_PROOF | Proof checked. The code scope equals the hypotheses. |
| seeded_structural (`structural_rules_v2`) | 83/4241/0 | none on file | The auditor proved both used branches. `isolated`: an S-vertex has a free closed neighbourhood; two nonadjacent S-vertices force q(H,3) <= T; three adjacent ones would make a free triangle. `clique_bearing`: equality in the amplification identity puts every triangle meeting the clique inside it; distinct-triangle capacity follows. |
| seeded_allocation (`isolated_capacity_rule`) | 1/392/1 | none on file | The auditor proved it. Free leaves of the S-anchors satisfy k+q(h-k, alpha) <= T with alpha 4 or 3. E(U) <= u²/4 (Mantel). H has alpha <= 4. |
| E61_T11_freepart | 46/97/13 | E61_T11_FREEPART_PROOF | Proof read; the U10, U11, U12 and U8 counts checked. Cover: exact replay. |
| E62_T11_freepart | 30/123/8 | E62_T11_FREEPART_PROOF | Proof read; scope max degree <= 8 = 62-f(21). Cover: exact replay. |
| E62_T12_eight_fours | 1/1/1 | E62_T12_EIGHT_FOURS_PROOF | Proof read; key steps checked. Exact profile match. |
| T12_W282_all_profiles | 3/3/3 | T12_W282_SEED8, T12_COMPLETE_FREEPART | Proof read. Exact Farkas; RUP case drat-checked. |
| T12_W283_all_profiles | 4/4/4 | T12_W283_TYPE_REDUCTION, C5 proof | Proof read. Exact replay. |
| T12_frontier | 15/15/10 | T12_FRONTIER_PROOF | Proof read; type-system rows checked. Its four-anchor clause is implied by T12_K4_direct. |
| T12_next_frontier | 5/5/5 | T12_COMPLETE_FREEPART_PROOF | Proof read. 2,614 exact Farkas; three C5 CNFs drat-checked. |
| T12_three_anchor_W286 | 1/1/1 | T12_THREE_ANCHOR_W286_PROOF | Proof read. 246 exact Farkas. |
| T13_W288_easy | 2/2/2 | T13_W288_EASY_PROFILES | Proof read; the incidence sum 22 vs 21 and the C5 argument checked. |
| T13_W288_typed | 1/1/1 | T13_W288_TYPED_PROOF | Proof read in summary. Exact Farkas; six CNFs drat-checked. |
| T13_W289_freepart | 1/1/1 | T13_W289_FREEPART_PROOF | Proof read in summary. Exact replay. |
| T14_W293_freepart | 1/1/1 | T14_W293_FREEPART_PROOF | Proof read; budgets 0, 3, 5 and the 19 < 42 step checked. |

"Exact replay" means the fresh v32 census (`--fresh-proofs`) regenerated the cover, rebuilt every integer matrix, and checked every integer Farkas vector (yA >= 0, yb < 0) in exact integers. Free-part rules were checked at the level of the written proof and its key inequalities. Their cover-enumeration code was cross-implemented by the producer but not reimplemented here.

## The 29 slots switched off

T14_degree3, T11_many_fours, unrestricted_q22_ten_triangles, E61_T10_freepart, K4_T11_T12_capacity, T11_few_fives, equality_clique_partition, triangle_incidence_partition, triangle_free_capacity, triangle_isolated_capacity, structural_rules_v2 (old table), isolated_allocation (old table), k4_two_fives, T8_incidence_allocation, T8_impossibility, seeded_K4, clique_attachment, T9_freepart_cover, T10_four_low, T10_two_fours, T9_two_anchor_strengthened, T9_one_anchor, T9_six_fours, T10_degree3_clique, forced_low_adjacency, T9_W288_two_anchor, T9_catalog_profiles, seeded_W286_aggregate and seeded_K4_attachment. None is needed for v36, so they were not audited.

## Branch split and continuous certificates

The 17 branches are exactly cases (a) to (g) of the case-split theorem in `github-repo/preprints/D4/paper.tex`. The split runs on M, then on nu(2.30) (>=27, =26 or <=25), then on d25 (<=2.2403 or >2.2403). Every M and every case is covered. Certificate domains are closed intervals, so each boundary value lies in a checked domain. The count-split bound uses the same split with the graph credit at entry 22.

The continuous certificates were checked as follows. `verify_order_stat.py` checks the radial kernel theorem: exact rational LDLᵀ for PSD; outward-rounded Bernstein branch and bound for K <= θΠ on the full closed domain 2<=d<=d'<=dmax, -1<=u<=τ(d,d'), with Arb lower bounds for Π; and 1D Arb bisection for each S+g <= m. The typed checker checks the three conditions of the typed certificate proposition: exact PSD factors, pair constants by branch and bound, triple constants by outward-rounded Bernstein, and W_s by bisection. The box drops and Π lower bounds use the proved monotonicity directions. The auditor reran the full November 24 replay (`fresh_replay.py`, 17 stages: 43 canonical certificates, base, residuals, contacts, graph anchor, the radial blend's signs and PSD, both censuses and the assembly). It took 1,511 s and exited 0, and `D4_final_reassembly.json` matched the stored one in every field except the timestamp. Its inputs are byte-identical to the v32 base.
