# The sharp triangle floor q(9,2) = 13

Let G have nine vertices and independence number at most two, and let H be
its complement. Then H is triangle-free. Write e for its edge count and
d_1,...,d_9 for its degrees. Counting triples by their H-edges gives

    triangles(G) = 84 - 7e + sum_i binom(d_i,2).

For a fixed degree sum 2e, the last sum is minimized when the nine degrees
are as equal as possible: replacing degrees a,b with a-1,b+1 when a>=b+2
reduces the sum by a-b-1>0. Checking the exact balanced value for every
integer e from 0 to 36 gives a minimum of twelve. The only way to reach
twelve is e=18 with all nine degrees equal to four.

There is no triangle-free four-regular graph on nine vertices. If it is
bipartite, degree sums on the two sides force equal side sizes, giving an
even number of vertices. Otherwise choose a shortest odd cycle. Its
length is five, seven, or nine. It has no chord, since a chord would give
a shorter odd cycle. Every outside vertex has an independent set of
neighbors on the cycle, of size at most the floor of half its length.
For a five-cycle the four outside vertices span at most four edges,
because their graph is triangle-free. For a seven-cycle the two outside
vertices span at most one edge. Thus the total edge counts are at most

    length5: 5 + 4*2 + 4 = 17;
    length7: 7 + 2*3 + 1 = 14;
    length9: 9.

None can have eighteen edges. Twelve triangles is therefore impossible,
so every such G has at least thirteen triangles.

For equality, construct H from the cycle 0-1-2-3-4-0 and the cycle
5-6-7-8-5. Add the eight crossing edges

    05,25,16,36,07,27,18,48.

This graph is triangle-free, has seventeen edges, and has seven degrees
four and two degrees three. Its complement G has exactly thirteen
triangles and independence number exactly two. The accompanying exact
receipt enumerates all 512 vertex subsets and all 84 triples of the
witness. Consequently q(9,2)=13.

This is a sharp statement for abstract graphs. It is not an optimality
claim about the complete packing strategy.
