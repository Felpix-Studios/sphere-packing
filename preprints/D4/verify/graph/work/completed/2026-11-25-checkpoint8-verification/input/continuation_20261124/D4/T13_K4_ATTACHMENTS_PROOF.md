# Four-anchor attachment capacity at thirteen triangles

Assume a22-vertex graph has61 edges, independence number at most five,
degrees in[4,7], exactly four degree-seven vertices, the inherited
20-vertex edge floor48, and the sixth certified triangle table. Suppose
the graph has exactly13 triangles.

The four degree-seven vertices form a K4: deleting a nonadjacent pair
would leave47 edges on20 vertices. Call these vertices the anchors.
Deleting one anchor leaves54 edges on21 vertices, whose certified
triangle floor is9. Hence each anchor belongs to at most four triangles,
three of which already occur in the anchor K4. Each anchor has only one
additional triangle incidence available.

If an outside vertex is adjacent to k anchors, each of these anchors
belongs to k-1 additional triangles involving this vertex and another
anchor. Thus k<=2. Two distinct outside vertices adjacent to the same
anchor pair would each consume the pair's extra triangle incidences,
which is impossible. Further, two doubled attachments cannot share an
anchor. The anchor pairs supporting doubled attachments therefore form
a matching on four vertices and there are at most two of them. Any other
triangles involving anchors can only reduce this capacity.

Each anchor has four neighbors outside the K4. There are16 outside
attachment incidences in total. With at most two doubled attachments,
at least14 distinct outside vertices must attach to an anchor.

A degree-four vertex has17 closed nonneighbors of independence number
at most four. These induce at least11 triangles by the sixth table, so
at most13-11=2 triangles meet its closed neighborhood. It cannot have
an anchor as a neighbor, since an anchor already lies in three triangles.
Consequently only the degree-five and degree-six vertices can attach.
The profile is impossible whenever their total number is less than14.

Replay checks the exact triangle and edge inputs, all64 subsets of the
six possible doubled anchor pairs, and the claimed minimum of14 distinct
attachments. The rule is conditional on the stated degree profile and
hereditary edge floor; it does not assert a universal triangle lower bound.
