# Excluding a three-hub-and-star packing at order 325

Consider odd ordinary bipartite bases of three hub sites and
profile (b,m)=(9,27),(11,21),(13,23). The first is complete.
For the latter two, each leaf loses either zero or two edges.
The three counts of omitted hub pairs thus sum to six or
eight respectively. Because the original degrees and actual
degrees at all hubs are odd, the three counts have the same
parity, and because their sum is even, each count is even.
Up to permuting hubs there are three profiles for the second
case and four for the third; the checker enumerates them.
These traces will be combined with one ordinary star.

Use the [exact spanning-tree projection and combined side
sector method](../2026-12-07-order-325-ordinary-frontier-packings/PROOF.md).
Let w be a low projection's hub sum, e its squared length
in the whole leaf zero-sum sector, and u_X,e_X its coordinate
sum and zero-sum squared projection on selected leaves X.
Use the following comparison coefficients for αw+βe+γu_X+δe_X,
minus the individually bounded deficits:

| (b,m) | X | α | β | γ | δ |
|---|---|---:|---:|---:|---:|
| (9,27) | empty | 11/9 | 13/20 | 0 | 0 |
| (11,21) | degree-one leaves | 13/11 | 17/25 | −1/100 | 3/50 |
| (13,23) | empty | 15/13 | 137/176 | 0 | 0 |

The checker enumerates every projected bit pattern allowed
by the norm and outside charge/parity filters. It sums
the exact positive deficits with their multiplicity caps,
using the common-neighbor cutoff and residual sum, and the
trivial cap by the number of lows if the residual inequality
supplies no stronger cap. Vector sums give exact coordinate
charges (including the term with negative coefficient);
the zero-sum sectors give trace lower bounds by minimum
eigenvalue nine less the high contribution. The exact
fractional middle-trace bounds after adding high trace are:

| (b,m) | 32/33 | 36/37 |
|---|---:|---:|
| (9,27) | 263/140 | 963/500 |
| (11,21) | 9451/4900 | 4971/2500 |
| (13,23) | 490387/240240 | 596779/286000 |

In 36/37, the [ordinary-star identity](../2026-12-07-order-325-ordinary-frontier-packings/PROOF.md)
at 13 highs gives fractional trace at least 1261/1750
(the checker replays this substitution). Together the
four components require fractional middle trace at least
67283329/10010000>6, impossible for orthogonal high-component
spans. This excludes the 27＋21＋23＋13 packing, not the
entire candidate row.
