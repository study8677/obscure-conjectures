# The 16-high norm-four E8 case exceeds the trace budget

Use the [rank and degree census](../2026-12-07-order-325-e8-norm-four-cap-16/PROOF.md)
and the [negative-dot norm-four root section](../2026-12-07-order-325-e8-norm-four-cap-26/PROOF.md).
The earlier census gives 23,520 normalized rank-eight
16-root selections after applying high-degree parity and the
minimum high degree six. This note excludes all of them.

Four explicit representatives are listed in the exact script.
For each, check sixteen distinct masks including zero, even
mask parity, no negative dot, even high degree at least six,
and a nonsingular eight-root basis. Permuting the seven sign
coordinates and translating by a selected mask preserve the
root Gram matrix: they act by orthogonal coordinate
permutations and sign flips. They keep the first doubled
coordinate one and fix the norm-four vector P along that
coordinate. The script generates the orbit of each representative
under adjacent coordinate swaps and all selected-mask
translations, obtaining 5,040, 10,080, 5,040 and 3,360
normalized sets. The orbits are disjoint. Their union size
equals the previous exhaustive census, so these reps suffice.

For one low let y be its projection to the component span,
q=||y||², s=y·P, and k the number of bit ones on retained
highs. The 256 bit assignments on a retained basis give
all possible y. Discard q>3 or any non-bit retained evaluation.
The outside common direction has squared norm
325/39−4=13/3, so by Cauchy–Schwarz additionally require
(1−s)²≤(13/3)(3−q). If q≥9/4 and k is odd, the
[short residual rule](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md)
cannot supply an exterior high neighbor and the total
parity is impossible. For each representative the remaining
patterns satisfy q≥2s except for exactly fourteen distinct
projections with (q,s)=(2,2).

Any exceptional projection occurs at most once. In fact,
two lows with identical such projection have residual norms
one squared and residual dot at most 1−2=−1. Their residual
sum would be zero; yet each residual pairs to 1−s=−1 with
the outside common direction, so the sum pairs to −2.

The total low charge is Σs=39·4−16=140. As each exceptional
projection has deficit 2s−q=2 and occurs at most once,
we get Σq≥2·140−2·14=252. High trace is 32.
Subtract the frame baseline 9·8=72 and the common correction
30·39·4/325=72/5 and divide by 25. The fractional middle
trace is at least 988/125>6, exceeding the entire available
budget even without any other component. This proves the
exclusion, hence a cap of 15 in this class and row only.
