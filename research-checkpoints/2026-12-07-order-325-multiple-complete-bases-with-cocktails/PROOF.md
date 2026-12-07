# At least two non-star complete bipartite bases plus cocktails

In the order-325 degree-36/37 row, suppose every high
component comes from a complete bipartite base or
a cocktail-party graph. Require at least two non-star
complete bases and at least one cocktail-party component.
We exclude this subfamily.

Use the [part-size bounds](../2026-12-07-order-325-one-complete-base-with-stars/PROOF.md)
for complete bases: parts a,b from two to nine, same
parity and a+b≥8. Stars have odd size 7, 9, 11 or 13.
The [cocktail bounds](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md)
give petal counts four through seven, but
[the broader C7 obstruction](../2026-12-07-order-325-no-c7-with-complete-bases/PROOF.md)
removes seven from this family. Each remaining cocktail
component with k petals has 2k highs, rank k+1, common
cost one, and fractional middle trace at least 97/125.
The corresponding star trace lower bounds were given
in the complete-base census.

Enumerate sorted multisets with total 84 highs, common
cost at most 25/3, and the sum of star and cocktail
fractional trace minima at most six. There are 514
profiles with exactly two non-star complete bases, 117
with exactly three,
four with exactly four, and none with more than four.

For each profile, form the local projected low types
described in the earlier checkpoints. On a complete base
the low projection marks a subset of one side, with
the ordinary charge, norm and zero-sum sector values.
On a cocktail component it is zero, an owner unit mark,
or half-integral with common charge 1/2 and squared
norm (k+1)/4. A nonzero component costs at least 7/8,
so at most three component slots are needed. Require
total projected squared norm at most three, even high
neighbor count, and the exterior common Cauchy bound.
The ordinary [short-residual rule](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md)
removes an odd local high-neighbor count when its
projection norm squared is at least 9/4. Also apply
the [C4+C6 half-pair obstruction](../2026-12-07-order-325-no-c4-c6-paired-halves/PROOF.md),
whose proof does not restrict other component types.

The resulting feature constraints are group common
charge equalities; ordinary sector lower bounds; at
least 28 half lows per cocktail component; the projected
trace cap; and the [two-sided common-direction frame moments](../2026-12-07-order-325-mixed-common-moment-caps/PROOF.md)
in unit directions and all pairwise sums and differences.
All are linear in the multiplicities of the finite low
types. Identical components are grouped, but the possible
nonzero slots are enumerated with their multiplicities.

The checker generates every retained low type. In each
of the 635 profiles the integer-weight witness has
nonnegative coefficients on lower-bound rows, evaluates
nonpositively on every type, and gives a strictly positive
value on the graph-wide necessary totals. This gives an
exact separation proof for the entire stated subfamily.
Packings with zero or one non-star complete base or with
other component forms are outside this checkpoint.
