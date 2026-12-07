# Small minimum-cost E7 sections and a uniform trace charge

Use the [cap of twelve](../2026-12-07-order-325-minimum-e7-cap12/PROOF.md)
and the [twelve-high computation](../2026-12-07-order-325-minimum-e7-order12-trace/PROOF.md).
The common projection squared norm is 3/2. The section is a
subset of the same 27 unit-dot root fixture. A high component
has minimum induced degree six and therefore at least seven
highs. The remaining sizes to check are seven through eleven.

The exact Python replay checks all retained sets of each size
with even induced degree and minimum degree six. It computes
the orbits under the 36 root-difference reflections from the
previous checkpoint and tests each representative over the
rationals. The results are:

| Highs | Eligible selections | Orbits | Rank-seven orbits |
|---:|---:|---:|---:|
| 7 | 0 | 0 | 0 |
| 8 | 135 | 1 | 0 |
| 9 | 720 | 1 | 1 |
| 10 | 243 | 2 | 0 |
| 11 | 9504 | 2 | 2 |

Only sizes nine and eleven need further trace bounds.
For each retained basis of rank seven, solve all 128 basis-bit
patterns and test their norm and evaluations on all retained
roots. The outside residual charge and short-residual parity
screens apply as in the cited twelve-high proof. For an
admissible low let z be its evaluation array against the full
27-root section and q its squared projection norm. The
[certificate](certificate.json) provides exact rational
weights d for each orbit and row. Compute the positive part
of d·z−q on each possible projection, bound multiplicity
by the residual-sum inequality and common-high-neighbor
cutoff, and subtract the full resulting deficit. The sum
of d·z is constrained by the graph vector sum, with its j-th
evaluation equal to M−Σ of the retained G_ij values. This
proves the exact following compressed trace lower bounds:

| Highs | Low trace in 32/33 | Low trace in 36/37 | Fractional middle trace in 32/33 | Fractional middle trace in 36/37 |
|---:|---:|---:|---:|---:|
| 9 | 171/2 | 207/2 | 121/70 | 531/250 |
| 11 | 167/2 | 203/2 | 383/210 | 551/250 |

Here add high trace 2m and compare to
63+(M−14)t+(M−9)(3/2)M/325. The twelve-high bound for
genuinely nonordinary E7 is 131/70 and 561/250, respectively.
Consequently any genuinely nonordinary minimum-cost E7
component at order 325 has positive fractional trace at
least 121/70 or 531/250 in the two rows. There is no claim
of an exclusion of an entire spectral row.
