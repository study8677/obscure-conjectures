# Exact transport certificates at cut 1952

The [grouped projection ledger](../2026-12-06-order-294-25-26-cut-1952-projection/PROOF.md) has 4,434 exact residual histograms, all with 61 mixed-degree-14 and 61 mixed-degree-18 highs and no other high types.

Apply the [integer edge transportation and lattice convex-envelope system](../2026-12-06-order-294-25-26-cut-1960-transport/PROOF.md) to each histogram at (C=1952). The exact verifier constructs the pair edge-capacity rows, the degree equalities, the weighted-edge moment equality, and the affine pieces of the lattice bound with this value of (C). The sparse integer dual combines its inequalities with nonnegative multipliers and its equalities with unrestricted multipliers. The verifier checks that the resulting coefficients of every nonnegative variable are nonnegative and the combined right-hand side is strictly negative.

The 3,840 certificate entries address distinct rows. All 594 rows without a certificate remain; none is asserted feasible. This does not exclude the cut.
