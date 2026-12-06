# Integer population grids at order 300

The row has degrees 47/48, roots 10/36/50 with multiplicities 3/47/249, and 72 highs. It remains [after the smaller-rank exclusions](../2026-12-06-order-300-nineteen-small-rank-exclusions/PROOF.md). The [maximum-volume Gram and moment method](../2026-12-06-order-245-five-exclusions/PROOF.md) gives 1,061 bases; ordinary exact real certificates exclude all but IDs 883 and 954.

At one support leaf of base 883, the real augmented moment system is not enough. For every retained type the observed population is a nonnegative integer. The exact verifier checks integer lower and upper limits on that population by appending the banned integer half-lines to the augmented system and testing supplied exact Farkas forms. These certified intervals then enclose every possible population vector. The verifier next row-reduces the exact **base** moment equations, with forced occurrences already subtracted, enumerates the integer values of all free variables inside their certified intervals, and checks that in each case some dependent variable would be nonintegral or outside its own interval. Thus this leaf has no possible integer population. Together with the existing support and real certificates this excludes ID 883.

The full replay checks 1,060 exact basis exclusions. ID 954 remains outside this checkpoint, so neither the row nor order 300 is closed.
