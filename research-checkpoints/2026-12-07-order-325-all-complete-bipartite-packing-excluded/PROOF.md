# Three or more complete bipartite bases with any ordinary stars

Consider the order-325 degree-36/37 row, under the
hypothesis that every high component is the line graph
of a complete bipartite base. Star bases are included,
and there are 84 highs. In this checkpoint we require
at least three bases that are not stars.

## Enumerating the family

Use the [size filters and projection identities](../2026-12-07-order-325-one-complete-base-with-stars/PROOF.md).
A non-star complete base has part sizes 2≤a≤b≤9,
same parity and a+b≥8. The least possible edge count
is 12 (for a=2, b≥6; for a≥3 the minimum is larger),
so there can be at most seven such components. Its
high count is ab, common cost ab/(a+b) and rank a+b−1.
A star has size 7, 9, 11 or 13, and its fractional
middle-trace lower bound is established in the same
checkpoint.

Enumerate sorted multisets of non-star pairs (a,b),
then stars of total remaining size. Keep multisets
only if their common costs sum to at most 25/3 and
the summed star-only fractional trace is at most six.
The exact enumeration gives 143 profiles with at
least three non-star bases. Each is checked here.

## Rational witnesses

Use the same low-type construction as in the
[two-complete-base case](../2026-12-07-order-325-two-complete-bases-with-stars/PROOF.md).
A low marks a subset of one side on each nonzero
component, and has at most three nonzero components.
Its type must obey squared norm, parity, exterior
Cauchy–Schwarz, and the short-residual degree test.
Even equal non-star bases retain separate charge and
sector coordinates in the script, so all their
possible distinct slot placements are included.
The star counts are grouped by size.

The constraints are the total low count, exact
common charges, angular sector lower bounds,
two-sided moment bounds in the component common
directions and residual direction, and the projected
trace cap using the full middle budget of six.
Each published integer weight vector evaluates
nonpositively on every retained type and has a
strictly positive necessary total, with nonnegative
weights for inequalities. The checker reproduces
the type list and verifies every one of the 143
witnesses in exact rational arithmetic.

For zero non-star bases the
[earlier star census](../2026-12-07-order-325-star-cocktail-farkas-certificates/PROOF.md)
eliminates pure stars. For one non-star base
the [69-profile reduction](../2026-12-07-order-325-one-complete-base-with-stars/PROOF.md),
the separate K5,9 proof and the
[last two proofs](../2026-12-07-order-325-last-two-complete-base-star-overlays/PROOF.md)
are complete. For two non-star bases the
[155-profile reduction](../2026-12-07-order-325-two-complete-bases-with-stars/PROOF.md)
and [final overlay proof](../2026-12-07-order-325-last-two-complete-bases-overlay/PROOF.md)
are complete. Thus no all-complete-bipartite high packing
survives in this row. This conclusion does not exclude a
packing with a high component of any other form.
