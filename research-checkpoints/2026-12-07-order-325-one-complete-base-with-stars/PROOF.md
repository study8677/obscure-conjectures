# One complete bipartite component together with ordinary stars

In order 325, degree 36/37, consider high graphs whose
components arise as line graphs of one complete bipartite
base K_{a,b} with 2≤a≤b, and otherwise only star bases.
They contain 84 highs. We establish exact exclusions
within this family only.

## Enumerating the allowed overlays

By the [site-intersection condition](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md),
if either of two sites has degree at least ten, they
share at most one neighbor. On either side of K_{a,b}
there are at least two sites, so both sides have size
at most nine. Every high has even induced high degree
at least six. In K_{a,b} that degree is a+b−2, hence
a+b≥8 and their parities agree. For an ordinary star
the same minimum and parity force odd size at least
seven, and the [odd site cap](../2026-12-07-order-325-odd-hubs-cap13/PROOF.md)
puts the size at most thirteen. Thus its possible sizes
are 7, 9, 11 and 13.

A complete base of sizes i,j has squared common cost
ij/(i+j) and rank i+j−1. The costs sum to at most C=25/3.
For a star of size s, put w=s/(s+1). The low projected
norm has the identity q=w_low+w e, with w_low the
hub coordinate and e the leaf zero-sum squared norm
(this is the usual projection of a marked subset
perpendicular to the signed bipartition vector). The
low hub sum is 39w−s, and the low leaf angular sum
is at least 8(s−1). Adding high trace 2s and subtracting
the baseline 9s and common contribution 30w/C gives
a fractional middle trace lower bound after division
by 25. The sum of these star lower bounds is at most
six. These necessary filters, plus 84 high vertices,
leave 69 multisets; no extra filters are implicit.

## Rational low-type tests

On any complete bipartite base, a low's bit pattern
is zero or marks a subset of exactly one base side.
To see this, if two sites on a side have different
coordinates, the bit constraints force their difference
to be one and force every site of the other side to
have the same coordinate. After shifting by the signed
bipartition gauge, the variable side is a 0/1 indicator.
If the first side is constant the same reasoning can
be applied with the sides reversed. For k marks on
the size-i side, the squared projection is
k−k²/(i+j), the common charge jk/(i+j), the high-neighbor
count jk, and the zero-sum squared projection on that
side k−k²/i. On the opposite side the zero-sum projection
is zero. A star is the special case of a marked leaf set.

Every nonzero component projection costs at least
7/8 squared norm, since i+j≥8 and for a nonzero count
the minimum of the concave quadratic occurs at an
endpoint (the other side has at least one site).
Thus we need only enumerate at most three nonzero
slots. Keep q≤3, even total high-neighbor count and
the residual common Cauchy condition. If an individual
component projection has q≥9/4 and odd high-neighbor
count, the [short-residual lemma](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md)
prevents any outside high and excludes this type.
Equal star sizes may be aggregated without losing any
necessary condition.

Use exact common-charge totals, and the sector lower
bound (9−j)(i−1) on lows for the size-i side of K_{i,j}
after subtracting its highs. Use the group and residual
[common-direction moment inequalities](../2026-12-07-order-325-mixed-common-moment-caps/PROOF.md)
for unit test directions and their pairwise sums and
differences. Finally bound projected low trace by
9 times total rank, plus 25·6 and the common correction,
minus 168 for the high trace. All constraints on the
type frequencies are rational linear equalities or
inequalities.

## Certificate outcome

The checker verifies 66 explicit integer separating
witnesses: each is nonpositive on every allowed type,
yet has a strictly positive necessary total, with the
appropriate nonnegative coefficients on inequalities.
The separate [K5,9 plus three S13 proof](../2026-12-07-order-325-k59-three-13-stars-excluded/PROOF.md)
excludes one of the other three. The only two overlays
not excluded by this work are K3,9 + S7 + S11 + 3 S13,
and K4,8 + 4 S13. This does not assert either is realizable
or does anything to packings outside this specified family.
