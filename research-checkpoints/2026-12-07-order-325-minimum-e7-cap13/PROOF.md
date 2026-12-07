# At minimum cost the order-325 E7 component has at most thirteen highs

Use the [minimum-cost E7 model and previous fourteen-high cap](../2026-12-07-order-325-minimum-e7-cap14/PROOF.md)
and the [scalar multiplicity constraints](../2026-12-07-order-325-minimum-e7-cap19/PROOF.md).
We consider the fourteen retained roots, hence thirteen omissions
from the full 27-root unit-dot section. The common projection p
has squared norm 3/2, and the sum of the full section is 18p.

The exact replay uses the same Gram fixture and rational inversion
as the 15-high result. Check all thirteen-omission masks, retaining
only those whose retained induced degrees are even and at least
six. There are 300,240, and every retained set contains seven
independent roots. The greedy basis cover uses 8,002 bases. For
each basis enumerate all 128 low bit assignments, solve them
exactly and discard projections of squared norm over three or
with more than thirteen nonbit evaluations on the full section.
There are 149 distinct eligible full evaluation arrays in the
result. The checker then tests every rank-seven mask and every
applicable nonstandard array; exactly 103,680 masks admit a
nonstandard array, and all applicable nonstandard arrays have
sum zero and squared norm two. In particular they have p-dot zero.
An array is applicable precisely when its nonbit positions are
all omitted. The seven basis tests guarantee that every actual
projection on each retained section is in the checked list.

The standard arrays are those of 0, p, r_i and p−r_i,
where the last two types are possible only for an omitted index.
As in the earlier scalar argument, the two multiplicities x,y
for each omitted index satisfy 2x+y≤4, and the multiplicity of p
is at most four. Thus twice the total low contribution to p-dot
is at most 4·13+12=64; nonstandard projections add zero.
But the graph-vector sum is M times the common vector and all
fourteen retained highs pair to one with p. Therefore twice the
total low p-dot is 3M−28, equal to 77 or 89 in these two rows.
This is impossible. Thus the rank-seven minimum-cost E7 component
has at most thirteen highs; neither entire candidate spectrum is
excluded by this result.
