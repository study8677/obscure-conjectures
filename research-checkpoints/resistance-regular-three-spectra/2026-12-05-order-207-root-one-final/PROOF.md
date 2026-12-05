# The order-207 root-one spectrum is impossible

Use the [preceding proof](../2026-12-05-order-207-root-one-neighbor-floor/PROOF.md)
for parity and the neighbor floor. There are 134 high vertices of
degree 21 and 73 low of degree 20. The high Gram norm squared is
13 for \(B=(L-18I)(L-23I)-2J=374E_1\), and its high vertex
deficit is 13 by \(LB=B\). A mixed edge loses at least one
since its integral product is at most 12; a distinct high profile
also loses at least one. Thus every high has at least eight
same-profile neighbors and an odd number \(k\) of low neighbors
with \(5\le k\le13\). Its triangle count is \((323-k)/2\).
The high-edge, high-nonedge and mixed-edge codegree bounds are
16, 15, and 14.

## Generalized line components

The base weight sums are \(23-k\), between 10 and 18. A
marked vertex with \(k=5\) or 7 has degree at least 14 in
the high graph. If an attachment could represent it, its
host would have weight 18 or 16, respectively. Weight 18 is
excluded by the bound 17 on any attachment host. At weight
16, an attachment vertex of high degree 14 would have
\(k=7\) and its high neighborhood would consist of 14
other star vertices. If the host has \(A\) attachment
pairs, their edges number \(\binom{14}{2}-(A-1)=92-A\).
The argument below verifies both the base-edge and attachment
cases.

First note that an ordinary edge at a large base weight
\(b\ge13\) cannot have a same-profile high neighbor at its
small endpoint. Such a neighbor is not an attachment because
the small endpoint has weight at most five and high degrees
are at least eight. In line coordinates the difference of the
two edge vectors has coordinate 1 at the large endpoint
and -1 at another base vertex. Since their \(B\)-profiles
are equal, \(G^2-5G=B+2J\) shows the difference lies in the
eigenvalue-five space of its frame operator, as in the
[root-one proof at order 204](../2026-12-05-order-204-root-one-equitable/PROOF.md).
For adjacent high vertices the difference has squared norm
2. But its squared products against high vertices incident
to the large endpoint total at least \(b-1\ge12\):
only a possible edge between the two nonzero coordinates
can cancel. This contradicts the total budget 10.
Attachment vertices have all their high neighbors in their
own star. Consequently every profile in a star of weight
13–17 has at least nine members there, and the entire star
has a single profile.

For a marked base edge, the possible endpoint weights are
filtered by the triangle upper bound of the two stars
plus at most \(a-1\) crossing triangles. With \(k=5\)
this leaves weights 1/17, 2/16, 3/15. There are no
crossing triangles: a common base neighbor has weight at
most \(a\), and its edge to the small endpoint would have
weight sum below ten. At weight 17 or 15 the host cannot
have attachments because an attachment would have odd
high degree, whereas all high degrees are even.

At 1/17 the marked vertex needs \(159-120=39\) mixed
triangles, but only \(16+10=26\) are possible: one
shared low per big-star high edge and the edges among five
lows. At 3/15 at least \(159-92=67\) are needed, but
the large star contributes at most 42, the small star
10 and the low edges 10, total 62. At 2/16 with \(A\)
attachment pairs, the internal count is \(105-A\).
The large star contributes at most \(30+2A\) shared
low wedges: each ordinary neighbour shares at least 14
highs with the marked root, and each attachment shares at
least 13. The small star and low edges contribute at most
five and ten. The upper bound \(45+2A\) is below the
needed \(54+A\), since \(A\le7\).

For \(k=7\) ordinary edges, initial weights 1/15, 2/14,
3/13, 4/12 are the only possibilities. The same argument
rules out crossings, so 4/12 only supplies 58 internal
triangles, fewer than the required 60. At 1/15 the high
component is a monochromatic clique on 15. The mixed
upper bound is \(14\cdot3+\binom72=63\), below
\(158-91=67\). At 2/14 or 3/13, any neighbor via
the small endpoint has at most \(a-2\) common highs
and seven common lows. The resulting product at most
\(a+2\) consumes a deficit at least \(11-a\) each.
The \(a-1\) small neighbors plus seven mixed neighbors
exceed the deficit budget 13 for \(a=2\) or 3.

It remains to treat an attachment at weight 16. Now that
k=5 is ruled out in generalized line components, all
ordinary base edges have weight sum at most 16 (by odd
parity and the earlier floor). A weight-16 attachment host
therefore cannot have a base edge. Its component is the
cocktail-party graph on 16 vertices, with eight opposite
pairs, all sharing one B-profile by the star argument.

An opposite pair shares 14 high neighbors, and its nonedge
codegree is 13+2=15, so it shares exactly one low.
In the coordinate realization, a marked attachment's low
neighbors thus include exactly one with center coordinate
one (it selects both members of the opposite pair) and six
with center coordinate one half (each selects just the
marked member). A center potential one selects all 16
highs in the star; a half selects one of each opposite
pair. At the marked vertex the potential-one low contributes
14 high common neighbors, so the mixed-edge codegree cap
14 leaves it no neighbor among the other six marked lows.
The six half-potential lows contribute seven high common
neighbors each; at most 15 low edges can occur among them.
Thus there are at most 14+6·7+15=71 mixed triangles.
The high neighborhood consists of seven opposite pairs and
has 84 edges, so at least 158−84=74 mixed triangles would
be needed. This contradiction also rules out the attachment case.

## Exceptional components

The exceptional slice and masked-neighborhood enumeration
uses the same method as in the
[order-204 projection proof](../2026-12-05-order-204-root-one-equitable/PROOF.md).
For k=5 it enumerates 16 high neighbors and five
low projections with total 159 triangles, and for k=7 it
enumerates 14 high neighbors and seven low projections
with total 158. The exact results exclude all exceptional cases.

Finally the trace gives 134 high vertices and 73 lows.
The largest Laplacian eigenvalue 23 bounds the mixed-edge
count by \(23\cdot134\cdot73/207=9782/9\), from the
centered high indicator. With \(k\ge9\) the count is
at least \(9\cdot134\), a contradiction.
