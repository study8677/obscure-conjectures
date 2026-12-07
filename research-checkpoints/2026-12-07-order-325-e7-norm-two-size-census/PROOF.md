# The norm-two E7 section at order 325 (degree 36/37)

For a rank-seven E7 high component with common projection P
of squared norm two, the only necessary section sizes that
survive the high parity, degree and rank filters are 12 and 16.
Their fractional middle traces are at least 99/125 and
119/125, respectively. These statements do not assert that
either type is realized by a full graph.

Use the [norm-two root section](../2026-12-07-order-325-e7-norm-two-mixed-packing/PROOF.md).
The exact script verifies that every norm-two vector in the
dual lattice is a root and lies in one Weyl orbit. For a fixed
P the 32 unit-pairing roots split into 16 disjoint dot −1
pairs. Any high set selects at most one root from each pair,
so there are at most 16 highs; fewer than seven cannot span
rank seven.

The C++ census independently chooses, for each of the 16 pairs,
neither endpoint, the first endpoint, or the second endpoint.
Each allowed root set appears once and all choices of sizes
7–16 are visited. No branch is pruned unless fewer than seven
roots could be selected even by filling every untreated pair.
A candidate is kept exactly when each chosen vertex has even
induced degree at least six. Python recomputes these conditions
on all emitted sets, rejects duplicates, and computes rank via
greedy nonsingular Gram extensions using exact rational
elimination. The resulting census is:

| Size | Passed degree and parity | Rank counts |
|---|---:|---|
| 7, 9, 11, 13, 14 | 0 | none |
| 8 | 60 | 60 of rank 5 |
| 10 | 192 | 192 of rank 5 |
| 12 | 3,280 | 1,840 of rank 6; 1,440 of rank 7 |
| 15 | 32 | 32 of rank 6 |
| 16 | 5,376 | 12 of rank 6; 5,364 of rank 7 |

For every rank-seven selection, the Python script enumerates all
128 bit assignments on a retained independent seven-root basis.
Each assignment determines a unique y and all retained
evaluations must be bits. For q=||y||²≤3 and s=y·P>0, it
verifies q/s≥1. If s≤0 then q≥s automatically. Thus
Σ_lows q≥Σ_lows s=39·2−m, where m is the number of highs.
Adding the high trace 2m, subtracting the frame baseline
9·7 and common contribution 36/5 and dividing by 25 gives
the two rational lower bounds. No floating optimization,
outside-charge filter or small residual approximation is used.
