# Minimum-cost E8 with sixteen highs: fractional trace bound

Use the [17–18 calculation](../2026-12-07-order-325-minimum-e8-order17-18/PROOF.md)
and the [complementary-pair fixture and affine projection method](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md).
The squared common projection cost is two. Sixteen highs select
one root in each of sixteen different complementary pairs,
omitting twelve pairs. The number of selected pairs is even, so
the reference degrees must all have a common parity, since
switching changes all degree parities by the same bit.

The exact C++ replay visits the 472,059 eligible omission masks
and their nine orbits under the 63 root reflections. In the first
orbit the span of p together with the reference roots has rank
seven. This bounds the rank of every orientation, since a reversed
root is p minus its reference root. So that orbit cannot give E8
rank eight.

For each remaining representative, use the exact rational affine
search to enumerate all deficit projections with s=p·y, q=||y||²,
q≤3, and q<2s. The only such projection with s in {1,2} is p.
All other deficit projections force the entire retained orientation.
Filter them by even degrees and minimum degree six. The surviving
noncentral deficit masks, in orbit order, number
12, 6, 0, 0, 12, 4, 40 and 40. For every surviving mask, the
noncentral q,s pairs are exactly eight copies of type
(s,q)=(3/2,2), each at a distinct y. Their vectors p−y are
orthonormal and make every retained root a sum of two coordinates.
Hence every orientation admitting a noncentral deficit has
ordinary coordinates.

As in the earlier proof, each q=2 projection with s≠1 has at
most one lift by its nonzero common residual charge. The total
deficit from q≥2s is at most ten, or at most two if the section
is genuinely nonordinary. The compressed trace is at least
4M minus the applicable deficit. This gives bounds 262/105 and
334/125 in the two rows, or 302/105 and 374/125 if genuinely
nonordinary. This is a component restriction, not a full
spectral exclusion.
