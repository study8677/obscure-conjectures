# No degree-24 vertex can have seven degree-23 neighbors

The first [order-208 floors](../2026-12-05-order-208-first-floors/PROOF.md)
give, at such a mark, 17 high neighbors, seven low neighbors and
199 triangles. The high-edge/nonedge and mixed-edge codegree caps
are 18/16 and 15. The low-pair cap is 14 whether they are adjacent
or not, by the projector formula. We already excluded k below 7
in the [previous checkpoint](../2026-12-05-order-208-rank-five-closed/PROOF.md).

## Discrete candidates

An attachment mark would have 17 common highs with its opposite,
exceeding 16. Ordinary marks have endpoint weights summing to 19
and a bipartite base by weight parity, so there are no shared
base leaves. The high-neighborhood edge lower bound is
(ege199-7cdot15=94). The exact endpoint arithmetic leaves
(1,18), (2,17), (3,16), (4,15); attachment pairs at a host
require odd weight at most 18 and at least 13. The pure-star
projection and codegree-cap bounds are those of the
[degree-30 checkpoint](../2026-12-05-order-208-rank-five-k10/PROOF.md),
with low/high/mixed parameters replaced by the ones here.
A larger host with A pairs uses 19−A total coordinates for its
two local stars at host coordinate 1/2, and can admit that
coordinate only for A≥7. With host coordinate 1 the marked low
meets both members of every pair, so at most 16−(b−2) marked
lows can have this coordinate. With host coordinate zero it
meets at most a+1 high neighbors of the mark. The arithmetic
script shows that only (2,17) with seven or eight pairs survives
these checks. In these two cases the generator builds all low
masks by fitting products 0/1 against the star roots and taking
their orthogonal projection; their residual Gram matrices are
checked directly by exact scaled Schur steps.

The exceptional mark cannot be E6 or E7: there are at most
sixteen high neighbors in those cases. In E8 apply the dominant
direction enumeration of the [previous checkpoint](../2026-12-05-order-208-rank-five-closed/PROOF.md)
with m=17 and e_min=94. There are 52 E7 directions whose signed-pair
score could be high enough. For each such direction z, enumerate
the choices zero, positive or negative from every one of the 28
root pairs, selecting exactly 17. Keep exactly the choices with
sum z in the perpendicular coordinates. The suffix pruning
sums the largest possible remaining absolute scores; it is
an upper bound and cannot omit any choice of sum z. The 1,310
resulting signed neighborhoods cover all marked E8 cases up
to the Weyl moves, which preserve every dot product.

A marked low vector projects onto the rank-eight E8 component
span. Its E8-lattice products are integral, so the projection
lies in the self-dual E8 lattice. As it pairs to 1 with the
marked root and has squared norm at most 3, it is an E8 root
of squared norm 2. It cannot be in a root pair already chosen
for a high: selecting the same root gives dot 2, and selecting
its opposite in the pair gives dot −1. Its residual is a unit
vector with integral pairwise products, so residuals group into
orthogonal directions up to sign. The checker tries each prior
residual group with both signs, and one new group. Any combination
of such groups and signs is a valid unit-vector Gram pattern.

## Local replay

For a high subset, choose seven low projections and the low
edges, allowing repetitions except where the Gram conditions
forbid them. Track all codegree capacities that are determined
by the currently chosen local vertices. For high edge (mark,u)
the deficit is at least max(0,18−7−deg(u) within the high
neighborhood). The mixed edges cost at least 14 of the mark's
27 total deficit; hence the sum of those high-edge bounds is at
most 13. The final triangle identity is e+c+l=199, where c
is the sum of the low masks and l the low edges. The mixed
cap implies c+2l≤105. Summed over the 21 marked low pairs, their
combined common-neighbor counts in the selected highs and lows
are at most 21·(14−1)=273 since they all share the mark. Convex
binomial load bounds and the available common-high capacities
give necessary pruning only.

The final edge and nonedge pair bounds, triangle count, and
residual tests reject every listed configuration. The ledger
contains per-direction exact counts and digests of the fully
replayed high-neighborhood and local-result lists. The other
ledger records both remaining ordinary searches. Thus k=7 is
excluded and its next odd possible value is 9.
