# Paired halves on C4 and C6 are impossible

Consider the order-325 degree 36/37 row. In each
[cocktail-party component](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md)
of k petals, the common projection is the owner unit axis.
A low projection is zero, an integral owner mark of length
one, or an owner half and k private halves with independent
signs. A half projection has squared norm (k+1)/4 and
common dot 1/2. Distinct low vectors have full dot either
zero or one.

Suppose a low x is half on C4 and C6 simultaneously.
These projections have norms squared 5/4 and 7/4, so the
entire norm budget three is used. The vector x is supported
precisely in the orthogonal sum of these two component
spans. Now take any other low y half on one of the two.
Its contribution to x·y from that component is
(k+1−2d)/4, where d counts the private sign differences.
For k=4 or 6 this numerator is odd. If y is not half
on the other component, its contribution there is either
zero or 1/2 (a possible integral owner mark). The sum
would have an odd numerator over four, not a bit. Thus
every half low on one endpoint is half on the other as
well, and their half counts coincide.

If y is integral on both, it can mark neither or both,
but not exactly one: a single mark contributes 1/2 and x
has no other support that could change this dot. The
integral owner-mark counts therefore also coincide. The
graph-vector sum gives the same total low owner charge,
h/2+n, on both components. However, an owner projection
of the global sum is 39, and the high roots on C4
contribute eight while those on C6 contribute twelve.
The required low charges are respectively 31 and 27,
a contradiction.

## Exact certification of fourteen packing exclusions

Use the [previous finite mixed batch](../2026-12-07-order-325-star-cocktail-farkas-certificates/PROOF.md)
and the [exclusion of all C7 mixtures](../2026-12-07-order-325-no-c7-in-mixed-batch/PROOF.md).
The 43 remaining profiles obey the same necessary
per-type parity, outside common charge, component
charge equality and angular-trace constraints as before.
The checker generates their admissible low types with
one additional rule: a type cannot be half on both C4 and C6.

For each listed profile let Y be that necessary type list.
The published witness acts on the vector made from the
constant one, the group common charges, the group sector
or half counters, and the negative projected norm q. The
checker verifies its value is nonpositive for every
type, and its coefficients on the lower-bound terms are
nonnegative. The weighted value at the graph-vector charge
totals and the trace and counter bounds is strictly positive.
Summing over actual lows would violate the first assertion.
This is a rational separation proof, not a reliance on
floating optimization.

There are fourteen such witnesses, leaving 29 mixtures
in this particular batch. This does not assert that any
of those twenty-nine are realizable, nor exclude the entire
degree-36/37 spectral row.
