# Coverage at orders 165–174

The corrected integral rosters agree at all ten orders.
The 21 candidates are mapped in CASES.tsv. There are no
candidates at orders 166, 167, 169, 172 or 173. The exact
rank-one tests are justified in the [earlier audit](../2026-12-05-integral-audit-through159/PROOF.md).
In the Gram cases use interpolation, primitive determinant
and volume bounds as in the [order-149 proof](../2026-12-05-integral-audit-through149/PROOF.md).
Restricted all-low or all-high basis classes have the
complementary trace strictly below one frame unit. The
rank-five basis class is justified separately below.

## Sharpened minimum products and multiplicity bounds

**165A.** The squared norms are 4 and 8 and the high
neighbor deficit budget is 16. Each distinct-profile
neighbor costs at least one, so degree 20 forces a
high-type population of at least five. Any product below
\(-2\) involving a high vertex forces an edge by nonnegative
nonedge codegree. A high endpoint cannot pay for all edges
to an entire such high type. A low endpoint adjacent to
such a high type would pay at least \(5\cdot7-13=22\)
even allowing the remaining mixed neighbors to save one
per edge, more than its budget 8. All products are
therefore at least \(-2\). The 16 Gram rows close exactly.

**165C.** The squared norms are 8 and 10. A mixed product
is at most 8 by Cauchy–Schwarz and integrality. All deficits
are nonnegative; an edge with negative Gram product would
exceed the matching endpoint's root-one deficit. Hence
the uniform lower bound is \(-5\). Each high vertex has
at least 20 same-profile neighbors at degree 30, giving
a multiplicity of at least 21. Both rows close.

**165B.** The norms are 5 and 8 and the high deficit
budget is 24. A high–high dot below \(-2\) forces every
cross-type edge, at cost at least 11 each. Both types
would then have size at most two. A high endpoint would
have at most one same-type neighbor and must pay at
least \(11+18>24\), a contradiction. A forced low neighbor
with dot below \(-2\) costs at least 11. If \(a\) of the
remaining neighbors are the identical high type, its
total loss is at least \(11+19-a\); consequently the
entire high type has at least seven vertices. The low
endpoint would lose at least 8 on each of those forced
edges; every other edge can save at most one, exceeding
its budget 15. Thus the high-involving minima are \(-2\)
and the low–low minimum is \(-3\).

**168B.** Norms are 10 and 16. At degree 34 and high
budget 32, a high type has at least three members.
A high–high dot below \(-6\) forces every such edge at
cost at least 23, impossible. If a low–high dot is below
\(-6\), the high endpoint pays at least 23 for that edge
and at least one for each of its other 33 nonidentical
neighbors. To stay within budget it needs at least 24
identical neighbors. The low endpoint then pays at
least 17 for each of the at least 25 forced edges, and
can recover at most two on each other edge. This exceeds
its budget 20. The uniform lower bound is \(-6\).

**174A.** The high norm is 18 and degree 34, so a root-one
budget forces at least 16 same-profile neighbors. Negative
products on edges incident to high vertices are impossible;
its remaining edge deficits are nonnegative. For low–low
pairs the original codegree bound gives the same minimum
\(-6\). All 94 Gram rows close exactly.

## The order-165 rank-five ledger

The low trace is \(60\cdot5=300\) and the scale is 228.
For the normalized Gram determinant sum the expected
number of low rows in a basis is \(300/228\). By the
[determinant count argument](../2026-12-05-order-144-rank-three-four/PROOF.md),
a fraction at least \(1-300/(2\cdot228)\) of the total
comes from bases with at most one low row. Dividing
by the number of such bases yields minimum determinant
550 for a chosen maximum-volume eligible basis.

BANDS.tsv partitions this enumeration into the two
possible low basis counts and disjoint first-product
bands of width two. These cover the distinct high–high
and mixed possibilities from \(-2\) through 7. The cap
ledgers have three contiguous stages per band, whose
local numbering and exact lengths are checked before
being joined. The independent witness-only integer
checker checks every one of the 2,195,642 basis rows,
keeping 762 prefix, 121 second-stage and 10 final-stage
rows. The saved hashes match the original generated
bands and retained streams.

Full frame or representative-neighborhood certificates
close all but four prefix rows. Choose the lexicographically
least canonical Gram key among eligible bases of maximum
volume. Eligible single or double replacements cannot
increase the volume or improve that key at equal volume.
This yields a verified superset of possible simultaneous
types. Two remaining rows give direct contradictions,
and two require 214 and 228 exact optional-type deletions
before a final contradiction. The conditional checker
verifies the support containments and every integer
Farkas certificate.

For 168A the same high-only tie rule closes the four
remaining rows after the ordinary exact replay. 165D
and 168C close directly, and 171A has no admissible
basis. Every nonempty replay list is covered.
