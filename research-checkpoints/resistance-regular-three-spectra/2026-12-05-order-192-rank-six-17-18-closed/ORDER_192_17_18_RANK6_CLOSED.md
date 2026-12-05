# Order 192: the rank-six 17/18 spectrum is excluded

This completes the case with degrees 17 and 18 and positive roots
4,12,20 of multiplicities 6,38,147. The previous checkpoint showed
that all 156 high vertices are in ordinary line-graph components
with connected bipartite bases and have three or five low neighbors.
We use the same shift H=20I-L, Gram energy minimum 8, normalized
center w of squared norm 48/5, and 36 low rows of norm squared 3.

## Small bases and star representations

For any base edge the endpoint degree sum is 15 or 17. A
bipartite base of order at most 16 must therefore be biregular
with fixed endpoint degree sum 15: degree is propagated by the
edge sum in a connected bipartite graph. At order 16, its edge
count would satisfy m=16ab/15 for endpoint degrees a+b=15.
The divisibility 15|ab then implies both 3 and 5 divide a,
impossible for 0<a<15. At order 15 the base must be complete
bipartite (each edge sum meets the total order). Order below 15
is impossible by endpoint sum.

All low projections onto a base have a 0/1 independent-star
representation. For large bases (at least 17 vertices) this was
proved before. At order 15 the same integer-potential variance
bound gives at most four coordinates off the mode: for five
or more the variance is at least 5(15-5)/15>3.
A negative coordinate in the complete bipartite base would
need every neighbor positive, so occurs only at a vertex
of degree at most three. If this degree is two or three,
all two or three vertices of the opposite part would be
selected positively. Their stars have degree 13 or 12, and
at most the remaining two or one nonzero coordinates can
cancel edges. This leaves at least 22 high neighbors, above
the low degree 17. The only degree-one base would be the
star K(1,14). A positive coordinate at its center is
impossible, by the leaf-edge triangle budget from the
preceding proof: any such low sees at least eleven of those
star edges, but none of them admits a mixed triangle.
Thus the star has no negative coordinates either. Each
leaf would then be selected five times, so the difference
of two leaf coordinates would have energy at most 2+10<16,
violating the frame minimum. The star is excluded.

Thus both parts of every component have at least two vertices.
For each component with part sizes p,q, degrees d_i and m
edges, let A,B be the two constants d_i plus the number of
low rows selecting coordinate i. These satisfy A+B=20 and
A,B>=8 by the frame bound on differences within each part.
We may label the parts so 8<=A<=10. Let K=A p+B q−2m be
the total number of selected coordinates across all low
projections in the component.

## Three additive bounds and an equality constraint

1. The normalized center of this component has norm squared
   w_C=pq/(p+q). All component centers are orthogonal, so
   sum w_C<=48/5. Also m<=17 w_C by Cauchy–Schwarz with
   the high-component row sum, which is at most 17. Thus
   each individual excess w_C−m/17 is between 0 and 36/85.
2. Its high span has dimension p+q−1. Let R be the sum
   of these ranks, so R<=45, the full rank of H. The norm
   squared of a low projection, in a base of order n,
   is s−t²/n if it selects s coordinates and their signed
   sum is t. Consequently the sum P of all projection
   energies is at least the sum over bases of (1−L/n)K,
   with L=4 at n=15 and L=3 otherwise. The frame trace
   on the complement of the high span is 108−P and at
   least 8(45−R), so P<=8R−252. Every low selects at most
   four coordinates altogether, since the energy per
   selected coordinate is at least 11/15 in any component
   and its total norm squared is 3. Thus sum K<=144.
3. If A=8, the differences between coordinates in that
   part attain equality in the frame bound. No low can
   select two vertices in that part. Moreover, fixing a
   high row outside the component and pairing it against
   the frame equation S(e_i−e_j)=8(e_i−e_j) shows that
   the number of its low neighbors selecting coordinate i
   is constant throughout the A-part. The high row has
   at most five low neighbors, and the A-part has at least
   seven coordinates: every other-part degree is at least
   15−8=7. Since each low picks at most one A-coordinate,
   the constant is zero. Therefore any low selecting an
   A-coordinate cannot have a high neighbor outside this
   component. It cannot select a coordinate in a different
   component either. It follows that the A-part selections
   in all A=8 components use disjoint low rows, and
   sum_{A=8}(8p−m)<=36.

## Terminal replay

The exact enumeration allows all part sizes and both degree
parities consistent with these bounds. On each base edge
with endpoint degrees a,b, the degrees have opposite parity,
the number of low neighbors is l=20-a-b in {3,5}, and the
triangle count (161-l)/2 is bracketed by the two-star
baseline plus the obligatory mixed contribution and the
upper allowance of extra mixed and low-low triangles.
The extra allowance per low is three for a 15-vertex base
and two for a larger base. A descriptor retains only the
minimum and maximum available degrees in each part and
checks the parity of the total degrees. This is an
overapproximation; it need not realize a graph.

There are 670 surviving descriptors for a single component.
The final search permits arbitrary repetitions and uses
only exact rational arithmetic. None of their multisets
covers 156 edges under the center, rank, trace, total
selection and A=8 bounds. This excludes the spectrum.
