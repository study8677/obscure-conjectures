# Exact transport check at cut 1970

The [first](../2026-12-06-order-294-25-26-cut-1970-first/PROOF.md), [higher-q](../2026-12-06-order-294-25-26-cut-1970-higher-q/PROOF.md), [q=15](../2026-12-06-order-294-25-26-cut-1970-q15/PROOF.md) and [expanded cap-19](../2026-12-06-order-294-25-26-cut-1970-cap19/PROOF.md) scopes remove 2,764,460 of the 2,799,913 weighted-edge histograms.

The other 35,453 rows are tested with the [exact convex transport relaxation](../2026-12-06-order-294-25-26-cut-1976-transport/PROOF.md) at cut 1970. The checker reconstructs each integer separating form, including the coefficient of each nonnegative variable and the right-side scalar, from the regenerated histogram matrices. Repeated work on structurally excluded rows is not counted or included. The certificate stream serializes ordered row and multiplier-index differences and zigzag-coded signed coefficients; the [prior format](../2026-12-06-order-294-25-26-cut-1972-transport/PROOF.md) changes storage, not the arithmetic.

The 35,080 exact forms leave 373 necessary histograms. These are not graph realizations, and this checkpoint alone does not exclude the cut.
