# The even ordinary 16+28+40 packing cannot occur

Consider three ordinary high components of the order-325
degree 36/37 row, with connected all-even bipartite bases
K4,4, 4-by-10 with 28 edges, and 5-by-11 with 40 edges.
An ordinary component is the line graph of the base.

For 4-by-10 all leaves have degree two or four. Exactly six
have degree two and omit hub pairs. Their six pair counts
sum to six, with even total at every hub. Quotient by the
24 hub permutations, discard disconnected bases and bases
violating the high degree minimum six, and eight profiles
remain.

In 5-by-11 the leaf degrees are again two or four; there
are two degree-two leaves and nine degree-four leaves.
Record two omitted triples and nine single omissions.
Each hub's omission count is odd, since its actual degree
is even and there were eleven possible incident edges.
Take one lexicographically minimal omission multiset per
hub permutation orbit and filter connectivity and the
line-graph degree minimum. Twenty-nine profiles remain.

Use the [sector and multiplicity replay](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md).
Let w be the sum of hub coordinates; u_B and v_B are the
coordinate sum and zero-sum squared norm on the entire leaf
side. Let u_X be the sum on the degree-two leaves and v_Y
the zero-sum squared norm on the degree-four leaves.
For K4,4 compare q to (3/2)w. For 4-by-10 compare it to
(125/98)w+(2/49)u_X+(25/49)v_B+(8/49)v_Y. For 5-by-11 use
the better bound of (15/11)w+(17/32)v_B and
(15/11)u_B+(17/32)v_B. The exact script enumerates all
necessary projections, bounds every positive deficit with
the residual multiplicity cap, and sums the comparisons.

The respective low traces are at least 86, 130, and
13245/88. Their fractional middle traces are at least
239/125, 411/175, and 1829/550 after the frame conversion.
The component spans are orthogonal. Thus the sum of
middle traces is at least 146031/19250>6, a contradiction
to the full budget. This does not exclude the entire row.
