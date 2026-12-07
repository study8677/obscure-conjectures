# At most 16 highs in a norm-four E8 component of the 36/37 row

Use the [negative-dot E8 model](../2026-12-07-order-325-e8-norm-four-cap-26/PROOF.md).
The 64 potentially high roots are indexed by the seven-bit
even masks, with dot negative at Hamming distance six and
dot one at distance two. The signed-root matrix in doubled
coordinates has row (1, (-1)^x_1, …, (-1)^x_7).

Translate all selected masks by one selected mask. This
normalizes the set to contain the empty mask; it is an
isometry acting by coordinate sign flips, so it preserves
all dots and the rank of the root span. Thus other masks
have weights two or four: weight six would be incompatible
with the empty mask.

Write T for the family of complements of the selected
four-masks, now triples. Two of the four-masks are
compatible exactly when the corresponding triples
intersect (the four-masks must intersect in at least two).
A two-mask is compatible with a four-mask exactly when
it meets the latter, i.e. it is not a subset of that
four-mask's complement. Two two-masks are always
compatible. Thus for fixed T the allowed two-masks are
exactly the 21 pairs minus the two-element subsets lying
inside any triple in T. With the empty mask, the largest
extension has size 22+|T|−|shadow(T)|. Every smaller
extension with the same T is obtained by skipping allowed
pairs, and every normalized set is uniquely represented.

The exact script enumerates all 1,278,686 intersecting
triple families once by adding triples in increasing order
and restricting the tail to triples compatible with every
already chosen one. It verifies the largest extension is
22. For each T it enumerates all its extensions of sizes
16–22. In the 36/37 row each retained root must have even
induced degree at least six. The script checks those
degrees by Hamming distance two, then computes exact
rational row rank on the degree-compatible sets:

| Size | Normalized extensions | Degree-compatible ranks |
|---|---:|---|
| 16 | 7,914,655 | 21 of rank 6; 22,946 of rank 7; 23,520 of rank 8 |
| 17 | 1,909,593 | 1,785 of rank 7 |
| 18 | 348,705 | 630 of rank 7 |
| 19 | 49,210 | none |
| 20 | 5,495 | none |
| 21 | 462 | 21 of rank 7 |
| 22 | 22 | none |

A genuine E8 component must have rank eight. Thus no size
17–22 works, and larger sizes do not even satisfy the
independence condition. This proves the asserted cap, not
attainment or a complete spectral exclusion. Among the normalized
rank-eight size-16 survivors, the counts with 2, 4, 6 and 7
vertices of induced degree at least 10 are 3,360, 5,040,
5,040 and 10,080, respectively.
