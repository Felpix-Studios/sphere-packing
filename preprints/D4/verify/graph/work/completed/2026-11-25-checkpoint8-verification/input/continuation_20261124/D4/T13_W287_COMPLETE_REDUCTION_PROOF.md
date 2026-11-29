# Complete proof framework for the three E61/W287/T13 profiles

This framework treats22-vertex graphs of independence number at most5,
61 edges,13 triangles, induced20-vertex edge floor48, and one of the
three degree profiles7^2 6^13 5^2 4^5,7^3 6^10 5^5 4^4, or
7^4 6^7 5^8 4^3. Each profile has a separate producer. Its exclusion is
accepted only when every case of its cover is closed. Search timeouts
are not exclusions, and excluding fewer than all tied profiles does
not lower the packing ceiling.

## Exact seeds and complete free-part cover

The initial cover uses the exact triangle induction with q(9,2)=13
and the independently proved q(13,3)>=16, together with the previous
seeds. This table has digest4c992f11420e85cf7d4386bd435e8520d12c147fe2241c7806657d01eb95c34f.
Later refinements add q(12,3)>=10, giving digest
fd3d925f770024e44b7f991ced3882d3e7eafd82b30d208b9a65156d79a151ad.
Both new minima are sharp: their lower proofs and explicit upper
witnesses are independently checked. The combined seed receipt binds
both tables, all425 new small-CNF refutations, and both exhaustive
witness checks. No sharpness of other conditional table entries is
implied.

Let U be the vertices in no triangle and H its complement. Every free
vertex has degree at most5. A free four has H-neighbor triangle-incidence
budget2, and a free five has budget4, from q(17,4)>=11 and q(16,4)>=9.
Their H neighbors are independent, and every such neighbor bears a
triangle. The exact required H-degrees are therefore nonnegative and
at most2 or4. A hypothetical independent five-set in U would dominate
H and its39 triangle incidences, while its total budget is at most20.
Thus alpha(U)<=4. The induced graph on U is triangle-free.

The vertex-incidence caps at degrees4,5,6,7 are2,4,5,4. Consequently
K5 is absent. The complete verified triangle-free alpha-four catalog
covers every U, including the empty graph. Every assignment of ambient
fours and fives up to the exact profile multiplicities is considered.
For every nonempty independent I in U, every possible integer size y
of its H-neighborhood union is tested. If r vertices of I have positive
H-degree, at least ceil(y/min(3,r)) triangles touch the union. Its
complement has independence number at most5-|I|, so the necessary test is

    ceil(y/min(3,r)) + q(|H|-y,5-|I|) <=13.

When r=0, y and the first term are zero. If |I|=4 the complement is a
clique with at most4 vertices because K5 is absent. This gives exact
integer covers with2480,67897,129393 ambient assignments and respectively
10,3949,13677 residual cases. All other assignments have an exact
H-degree or independent-union contradiction.

The empty-U cases have the separate complete analytic proof in
T13_W287_EMPTY_U_ANALYTIC_PROOF.md. The optional130-CNF corroboration for
the third profile is not a dependency of the analytic theorem.

## Necessary population and edge-flow systems

A type(P,d,t) specifies a bearing vertex's exact U-neighbor set, ambient
degree and positive triangle incidence. The exact integer systems in
catalog_type_constraints_v2.py, the neighbor constraints, and the
edge-flow constraints are the same necessary systems proved in
T13_W288_TYPED_PROOF.md. The complete case data supply the new degree
multiplicities, exact H edge count, U graph, and allowed union ranges.
The inherited proof uses only these data, n=22,E=61,T=13 and the stated
hereditary bounds; it does not rely on the old degree multiplicities.

In particular, population variables have exact ambient-degree totals,
total triangle incidence39 and exact free-vertex neighbor counts.
Triangle budgets, one-triangle-neighbor inequalities, possible neighbor
types and free-five domination constrain the populations. Iterative
removal of a type with no possible required neighbor is safe by
induction. Exact supply inequalities count the remaining possible
supporting types. For edge-flow systems, y_ij counts edges between
compatible types; exact degree-flow equalities, neighbor-incidence
bounds and broad endpoint population capacities are all necessary.

All sevens are pairwise adjacent: otherwise deleting a nonadjacent pair
leaves47 edges on20 vertices. Thus when there are four sevens each lies
in at least3 triangles. The third profile's type systems impose this
additional incidence floor before their safe neighbor-type removal.

For the third profile there is a further attachment-capacity inequality.
The four sevens form K4, and each has at most one additional triangle
incidence. Their16 attachments outside K4 must reach at least14 distinct
vertices; only the15 fives and sixes are eligible, so at most one of
these15 vertices is unattached. A free five can neighbor at most one
anchor. The exact number of attached free fives is therefore the sum,
over the four anchor types, of their free-five neighbor counts. A
bearing type of degree5 or6 which is incompatible with every possible
anchor type is certainly unattached. Consequently

    number of free fives
    - sum of free-five neighbor counts at anchor types
    + population of eligible H types with no compatible anchor type
    <=1.

The last term counts only a subset of unattached bearing vertices, so
this inequality remains necessary even if other types are unattached.
It is the extra exact row used in the final third-profile certificates.

Every recorded Farkas vector is checked using Python integers: all row
multipliers are positive integers, the combined coefficient of every
nonnegative variable is nonnegative, and the combined right side is
strictly negative. Matrices are fully reconstructed and hashed. A
floating-point LP outcome is never accepted as a proof.

## Explicit label maps

Some cases differ only by relabeling U. Every used map is an explicit
permutation. The verifier checks all U edges, ambient degrees, required
H-degrees, triangle budgets, independent sets and their allowed union
ranges, as well as the invariant H degree multiset and edge count.
This maps any actual graph in the source case to the representative.
H vertices remain freely relabelable within each exact ambient-degree
class. No guessed canonical ordering removes a graph.

## Remaining necessary graph formulas

For a retained representative the formula fixes its U graph, its exact
ambient degrees and the forced clique among the sevens. All other
edges remain variables. Triangles touching U are forbidden. Every
H-triangle variable is exactly equivalent to its three edges, and the
formula requires exactly13 triangles. Each H vertex selects an allowed
type of its ambient degree, fixing its U neighbors and exact triangle
incidence. Incompatible selected types cannot be adjacent. The weighted
triangle-incidence budgets at each free vertex are encoded exactly.
An edge in every six-set enforces independence number at most5.

There is also a direct closed-neighborhood triangle count for every
bearing degree-four vertex. For a triangle S not containing v, a hit
variable is equivalent to "S is a triangle and at least one v-S edge
exists". For a triangle containing v the hit is its triangle indicator.
Their exact sum is at most2, because the other17 vertices have
independence number at most4 and at least11 triangles. The conjunction
and disjunction clauses are equivalences, and all cardinality states
use the previously independently checked exact recurrence.

Within each H degree class, selected type indices are nondecreasing.
This is a valid label choice: all other constraints are invariant under
relabeling within the class, including the forced anchor clique.
Each accepted formula is rebuilt byte for byte and its complete saved
trace is checked by the standalone integer RUP checker. Source files,
CNFs, proof traces, exact coefficient data and receipts are hash-bound.

## Scope of acceptance

A profile-specific receipt is produced only after the union of its
analytic, exact Farkas, explicit-map and checked graph-refutation cases
covers the complete case list. It states precisely which profile is
excluded and how many systems or graph refutations were required.
The packing bound is updated only after those completed rules are
inserted into the full inclusive census and every packing branch is
reassembled with outward rounding.
