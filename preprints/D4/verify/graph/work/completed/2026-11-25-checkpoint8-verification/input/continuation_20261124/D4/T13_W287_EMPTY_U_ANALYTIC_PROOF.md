# Analytic exclusion of all three W287/T13 empty free parts

The graph has22 vertices,61 edges,13 triangles, independence number at
most five, and one of the three W287 profiles listed in the receipt.
Assume every vertex belongs to a triangle. The exact table gives
closed-neighborhood triangle budgets C4=2,C5=4,C6=6. Deleting a
seven leaves54 edges on21 vertices with at least9 triangles, so its
triangle incidence is at most4. The induced twenty-vertex edge floor
is48, making every pair of sevens adjacent.

Every degree-four vertex has incidence exactly2. Incidence1 is impossible
by the one-triangle-neighbor lemma with four bearing neighbors, which
would require budget at least3. The two neighborhood edges must be a
matching: otherwise some bearing neighbor is not in either of the two
triangles at the center, adding a third triangle to its closed budget.
All four neighbors therefore have incidence1. Distinct degree-four
vertices are nonadjacent, since their neighbors have incidence1, and
have disjoint neighbor sets. A shared neighbor would need its unique
triangle to contain both nonadjacent centers, which is impossible.

A degree-seven vertex has incidence at least2 by d-t<=5. Thus each
four occupies a disjoint five-vertex bowtie and no seven is among its
leaves. For the first profile, five such bowties plus the two sevens
would need27 vertices. For the second, four bowties plus three sevens
would need23. Both exceed22.

The third profile has four sevens, which form K4. Each has three
internal triangle incidences and at most one additional incidence.
An outside vertex can attach to at most two anchors. A doubled
attachment uses the unique extra incidence at both endpoints. Distinct
doubled pairs must therefore be disjoint, so there are at most two.
The anchors have16 outside attachment incidences altogether; hence at
least14 distinct outside vertices attach to an anchor. This is also the
previous completely checked four-anchor attachment-capacity lemma.

A degree-four vertex cannot attach to an anchor, since C4=2 and every
anchor already has incidence at least3. The only eligible vertices are
the eight fives and seven sixes, totaling15. Choose any of the three
four-centers. Its four distinct leaves have incidence1 and ambient
degree5 or6: all fours have incidence2 and all sevens have incidence
at least3. Because the free part is empty, such a leaf has h=d bearing
neighbors. The one-triangle-neighbor inequality bounds every neighbor's
incidence by C(d)-d+2, which is1 for a five and2 for a six. Thus none of
these four leaves can attach to an anchor. At most15-4=11 eligible
vertices can attach, contradicting the required14.

This excludes the empty-free-part case of all three profiles by exact
inequalities alone. The separate130-case CNF proof remains a complete
corroboration for the third profile; this analytic theorem does not
depend on those CNFs. Nonempty free parts still require their own
complete cover and proof before a packing bound can improve.
