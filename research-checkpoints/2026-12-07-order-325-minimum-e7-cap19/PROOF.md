# Minimum-cost E7 components at order 325 have at most nineteen highs

Use the [27-root section and frame identity](../2026-12-07-order-325-minimum-e7-cap21/PROOF.md) for the exceptional rank-seven components of cost (3/2). Only retained sets of size 20 and 21 remain to be excluded from that checkpoint. Write J for the set of omitted roots, of size seven or six, and P for the section's cost-minimizing dual vector. The full section frame has eigenvalue 18 in the P direction and 6 on its perpendicular. The full vector sum of the roots is (18P).

## Parity and allowable low projections

Every high has an even number of high graph neighbors in either order-325 row by the [cubic parity check](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md). The section's induced high graph is 16-regular, so every retained root must meet an even number of omitted sites. The exact replay retains 4,752 six-omission masks and 13,662 seven-omission masks.

On each retained set the replay verifies an independent seven-root basis. It first tries to reuse a previous basis disjoint from J. If this fails, it greedily inserts independent retained roots in increasing index order until seven are chosen. This produces 577 bases in total, with the same basis check proving that every retained set in the replay spans rank seven. Each low projection has norm squared at most three and has 0/1 dot products on a retained basis. For every basis the program runs through the (2^7) bit vectors, reconstructs the associated projected vector by the rational inverse Gram matrix, and computes its full 27-root evaluation, restricting squared norm to at most three. It discards any full evaluation with more than seven non-bit entries. It finds 123 evaluations, including the 56 full evaluation types of (0,P,r_i,P-r_i). The other evaluations have 67 distinct defect masks, none of which fits in any parity-passing omission mask. Thus every actual low projects to one of the standard types; in the last two types its index i must be omitted (the bit at i is two or minus one otherwise).

## A scalar budget rules out both sizes

For each omitted index i, let x_i and y_i count lows projecting to r_i and P−r_i, and let z count those projecting to P. A common projection of squared norm s>1 occurring n times has residual vectors of squared norm 3−s and pairwise residual dots at most 1−s. Squaring their sum yields n(s−1)≤2, hence x_i≤2, y_i≤4 and z≤4.

These individual caps cannot be reached together. The dot of the projected vectors r_i and P−r_i is −1. The residuals of the two types have squared norms 1 and 3/2, so their mutual residual dot must be exactly +1: their full dot is an adjacency bit and the other possibility, +2, exceeds the Cauchy–Schwarz bound.

If two lows project to r_i, their residuals are opposite unit vectors: same-projection residual dot is at most −1. They cannot both have dot +1 with a residual from the other type. Thus x_i≥2 forces y_i=0. If one low projects to r_i and two project to P−r_i, the latter two residuals both have unit component in its unit residual direction. The rest of each has squared norm 1/2, making their mutual residual dot at least 1/2. But coincident projections of squared norm 3/2 require mutual residual dot at most −1/2. Thus x_i>0 and y_i>0 imply x_i=y_i=1. In every case
`2x_i+y_i≤4`.

All graph vectors sum to MP, when projected to the component span, for M=35 or 39. The retained highs contribute m=27−|J| to the dot with P, and outside highs contribute zero. Since P²=3/2, and the three nonzero low types have P-dots 1, 1/2 and 3/2, doubling the low contribution gives
`3M−2(27−|J|) = Σ_i(2x_i+y_i)+3z ≤ 4|J|+12`.
For |J|=6 or 7 the required left side is strictly larger for either M. This excludes both sizes, so the minimum-cost E7 component has at most nineteen highs in either row. It is a component bound, not a full spectral-row exclusion.

The parity/basis reduction was derived independently in parallel. The attached replay uses rational inverses and integral numerator evaluation; the scalar budget replaces a separate vector-coordinate case analysis.
