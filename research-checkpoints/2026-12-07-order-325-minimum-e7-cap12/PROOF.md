# Minimum-cost E7: at most twelve highs in the order-325 rows

Use the [thirteen-high cap](../2026-12-07-order-325-minimum-e7-cap13/PROOF.md)
and its 27-root unit-dot fixture and scalar multiplicity argument.
We now consider thirteen retained roots, so there are fourteen
omissions. The common projection p has squared norm 3/2 and
the 27-root sum is 18p.

The exact replay enumerates all parity-allowed masks of this size,
with induced high degree at least six. All 246,240 such masks
have rank seven; they are covered by 10,652 selected independent
bases. Enumerate all 128 low basis-bit assignments, rejecting
squared norms above three and more than fourteen nonbit
evaluations in the full section. This produces 155 evaluation
arrays. Test which nonstandard arrays are applicable by checking
that their nonbit positions are all omitted. The checker finds
123,120 masks with an applicable nonstandard array, and finds
only (squared norm, p-dot) types (3/2,−1/2) and (2,0) among
such projections. In particular they cannot increase the scalar sum.

As established in the previous cap, the two standard
same-index multiplicities obey 2x+y≤4 per omitted index, and
at most four lows can project to p. Thus twice the scalar
sum from lows is at most 4·14+12=68. On the other hand, the
graph-vector sum is M times the whole common vector and each
of the thirteen retained high vectors pairs to one with p.
Twice the required low p-dot sum is 3M−26, which is 79 in
32/33 and 91 in 36/37. This excludes the thirteen-high
minimum-cost component, not either entire spectrum.
