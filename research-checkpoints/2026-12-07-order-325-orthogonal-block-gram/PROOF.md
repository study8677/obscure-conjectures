# Coupled Gram tests for orthogonal projection blocks

This checkpoint concerns the 20 open profiles in the order-325
degree-36/37 mixed component family after the
[seven-required-types exclusion](../2026-12-07-order-325-seven-required-types/README.md).
It establishes further restrictions, not whole profile exclusions.

## Simultaneous residual and high-contrast tests

Use the types and projected slots in the
[bit-conditioned model](../2026-12-07-order-325-bit-conditioned-overlap/PROOF.md).
A type fixes the total squared norm q of its projection onto the
high span, its charge on each component-group common axis, and its
exterior charge. For a group of equal high components with common
axis of squared norm W, removing charge x subtracts x²/W from the
projected squared norm. For a pair, the corresponding common-axis
dot is x y/W.

For each group, check all allowed low layouts. A mark vector on a
complete bipartite component has squared norm k−k²/v when k
sites of a base of size v are marked; a cocktail owner contributes 1,
and a half on r petals contributes (r+1)/4. Sum over the slots.
If every active type has a fixed squared norm on that group, keep its
centered projection as a separate orthogonal block. Combine all
other groups into one remainder block, whose squared norm is
fixed by q and the known group norms. The exterior residual after
removing its common axis is a further block.

For each vertex pair, enumerate aligned slot overlaps to get all
possible group projection dots simultaneously. Subtract the common
axis contributions group by group. A full Gram bit b determines
the exterior residual dot from the high-slot dots and the exterior
charge. Apply the prior fixed-dot exclusions. This yields a finite
set of **tuples** of block dots for the pair. All blocks of any
actual realization must be positive semidefinite and must use the
same tuple for each pair; checking each block with independently
chosen tuples would be a weaker test.

Enumerate these tuples using simultaneous exact L D Lᵀ insertion
in the separate matrices, following the
[anchored Gram search](../2026-12-07-order-325-anchored-residual-gram/PROOF.md).
For three rows, the verifier may instead use all the two-by-two
minors and the Gram determinant in each block. A zero block norm
makes its row identically zero after the two-by-two tests. This proves
26 multiplicity bounds, 73 forbidden triples, and 23 further
impossible pair-dot values conditioned on already required types.

## Multiplicity bounds by a sum of residual vectors

For m vectors of one type, let d be their exterior residual squared
norm and h the largest possible pair residual dot. Then

    ||sum r_i||² ≤ m d + m(m−1) h.

An empty pair domain gives m≤1. If h<0, nonnegativity gives
m≤1+d/(−h). If there is a distinct required anchor of exterior
residual squared norm D>0, separately group the vectors by the
sign of their dot with the anchor. In each nonempty sign class let
c be the least admissible absolute dot. The class sum has squared
norm at least m² c²/D, by Cauchy applied to its dot with the anchor.
When c²/D>h the class therefore has m≤(d−h)/(c²/D−h); sum the
integer floors across classes. If the pair domain to the required
anchor is empty, no such vector can occur. The verifier checks 38
multiplicity bounds by these rules. Bounds from the two methods
need not concern distinct types.
