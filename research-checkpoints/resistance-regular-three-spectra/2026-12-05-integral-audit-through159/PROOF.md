# Closure of the integral spectra in orders 150–159

The corrected roster has 30 spectra; CASES.tsv assigns all of them.
There are no candidates at 151, 155, 157, 158 or 159. The simple
projector checks use the rational squares and signed population
constraints described in the [order-149 proof](../2026-12-05-integral-audit-through149/PROOF.md).
Signed populations must sum to zero. From each occupied type the
sum of the largest possible signed neighbor weights (excluding
the vertex itself) bounds the required eigenvector neighbor
sum. For the zero-supported simple case, a negative codegree
at an opposite-sign nonedge forces all opposite-sign edges;
their total eigenvector deficit alone is already too large.

## Gram coverage

Use the same projector interpolation, maximum determinant and
primitive determinant arguments as the order-149 audit. Each
label here chooses a high-only basis, except 154B, which allows
all rows. For every high-only label the total low-row squared
norm is strictly below the projector scale, so the high rows
span. The exact Gram record hashes agree with the restored
reference, and the replay recomputes every code with integral
bounds before reading the certificate.

In 150F the frame norms are 19 and 20 and the distinguished
root is 1. A mixed product is at most 19 by Cauchy–Schwarz and
integrality, hence no product on an edge can be negative:
each endpoint would then lose more than its whole budget \(q\).
This gives uniform floor \(-7\). At any high vertex a
distinct-type neighbor costs at least 1; degree 33 and
budget 20 imply at least 13 same-type neighbors. The ledger
therefore uses at least 14 copies of each high basis profile.

In 154A the low rows are zero and the high norm is 6, with
root 2 and degree 20. Distinct types cost at least one toward
the high deficit 12, so every type of high row has at least
eight same-type neighbors and hence size at least nine.
A high–high product below \(-2\) forces every edge between
those two types. Two such neighbors would cost at least 18
and exceed the deficit, so the true high–high minimum is
\(-2\). The generator and exact ledgers use that floor and
the nine-copy high-type condition.

## Analytic tails

The two order-150 degree-12/13 spectra are excluded in
[the root-one proof](ROOT_ONE_150.md). At 150A the exact
clique ledger constrains the only remaining support to
the three high directions and their signed halves; the
[rank-two proof](RANK_TWO_150A.md) closes it.
The 150B and 150D conditional tails check every compatible
support. 150G uses exact conditional deletions of optional
types with a final contradiction; the public checker
validates containment, order, and coefficients. The
other order-150 Gram cases close directly.

For the simple-root order-152 case with degrees 41/46 and
roots 2,38,48, the rank-one frame gives signed weight
magnitudes 2 and 3. A high vertex has weighted deficit 6
relative to 46 copies of its own signed weight. Each
neighbor outside its own signed high type costs at least
one, so each occupied high sign contains at least 41
vertices. Only one high sign is possible among 44 high
vertices; normalize it to positive. Every high vertex has
at least three low neighbors, since only 43 other highs
exist. A negative low costs five and the other two low
neighbors cost at least one each, so no negative low is
adjacent to a high. Moreover a negative low and positive
high have zero common neighbors: their unscaled projector
product is \(-12\) and the shift is \(+12\). A positive low
adjacent to a high thus has no negative low neighbors. All
of its 41 neighbors have weights at least 2, contradicting
its eigenvector sum \(2(41-2)=78\). Such a positive low
exists because a high has at least three low neighbors.

At 153A an integral-coefficient population equality with
right side \(98/3\) excludes the final support; the replay
derives this by rational row reduction. For 154A the only
remaining integral support comprises 34 low zero vectors
and four high types of size 30, mutually at product \(-2\)
and norm squared 6. A cross-type high nonedge has no
common neighbors. If an edge joins distinct high types,
every same-type neighbor of its first endpoint must
therefore also be adjacent to the other endpoint. That
would give the latter at least nine cross-type neighbors,
each costing eight of its budget of 12. Hence no such
cross-type edges occur. Each high vertex has exactly two
low neighbors (cost six each) and 18 inside its type.

The complement of the high induced graph on one type is
11-regular on 30 vertices. If two vertices are adjacent in
this complement, they have prescribed original codegree 8.
Within the type the two original degree-18 neighborhoods
already share at least \(36-28=8\) vertices. Equality
forces their union to cover all 28 others. Thus the
complement has no triangles. For a complement nonedge
with codegree \(t\), the original inside-type codegree is
\(28-22+t=6+t\), and the full original codegree of that
same-type edge is 12, so \(t\le6\). At a complement vertex
the \(11\cdot10=110\) length-two walks with a different
endpoint must all end at its 18 nonneighbors, which
allow at most \(18\cdot6=108\). This contradiction closes
154A. The remaining 152A/B, 154B and 156A cases close
through their exact ledgers, including the compatible
support tail for 154B.
