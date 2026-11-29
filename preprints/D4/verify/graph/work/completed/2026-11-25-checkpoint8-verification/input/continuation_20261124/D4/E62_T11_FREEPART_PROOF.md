# Excluding eleven triangles at E=62

Assume a22-vertex graph has62 edges, independence number at most five,
and the inherited21-vertex edge floor54. Its maximum degree is at most
eight. Suppose T=11.

The free-part argument and complete eight-case cover in
E61_T11_FREEPART_PROOF.md apply unchanged. Here is why no step before
the final degree capacity depends on E=61. The sixth table rules out
degrees at most three via q(18,4)>=14. Every degree-four vertex and all
its neighbors are triangle-free, via q(17,4)=11. A free degree-five
vertex has H-neighborhood incidence budget two, via q(16,4)=9. A free
vertex cannot have degree at least six because its neighborhood is
independent. Independent five-sets in U would cover all H with incidence
at most ten instead of33, so alpha(U)<=4; q(14,4)>0 gives |U|<=13.

If U were empty, degree four would be impossible. A degree-five vertex
would have incidence at most two from its closed-neighborhood complement,
but the general free-neighbor inequality would require incidence at
least5-11+9=3. All22 degrees would then be at least six, contradicting
the degree sum124<132. Hence U is nonempty and |H|>=9. A K5 would
account for ten triangles and all remaining triangles could add at most
three triangle-bearing vertices, giving |H|<=8. Therefore no K5 occurs.

The same free-degree ranges, every independent-union constraint, and all
29265 ambient-degree colorings are consequently necessary. The exact
catalog and full cover are freshly replayed, yielding the same eight
cases, all ambient degree five. No new isomorphism assumption is used.

The only changed incidence bounds are on H. Its vertices have degrees
five through eight. A degree-five vertex has incidence at most two by
the closed-neighborhood complement. For degrees six, seven and eight,
deletion leaves56,55 and54 edges on21 vertices; the exact table floors
are7,8 and9. Their incidences are thus at most4,3 and2. In particular
every H incidence is at most four, and incidence four forces ambient
degree six. Incidence one forces ambient degree at most six, by the
independence bound in a neighborhood. Each H vertex has at most four
U neighbors because those neighbors are independent in the free graph.

The U8 case is still excluded by its sixteen nonedge-to-independent-
triple extension maps: those triples require disjoint H-neighborhoods,
so sixteen crossing edges would need more than the fourteen H vertices.

The U11 and U12 cases still force respectively at least five and four
incidence-one H vertices, giving total incidence at most29 and28 rather
than33. These arguments use only the upper incidence cap four.

For each U10 cubic case, twenty crossing edges force at least five
incidence-one H vertices. With |H|=12 and total incidence33, the cap
four forces exactly five such vertices and seven vertices of incidence
four. Both classes have ambient degree at most six, so the H degree sum
is at most72. Its actual value is124-5*10=74, a contradiction.

All eight cases are excluded. The result is conditional on E=62 and the
inherited degree cap eight; it does not assert a universal q(22,5)>=12.
