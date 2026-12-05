# Sign-class size and low-degree population constraints

Take a nonempty class (S) of value (+1) in an integral
4-eigenvector whose entries are at most (+1), or a class of
value (-1) when entries are at least (-1) (change signs).
For (xin S), its neighbor sum in this orientation is (d_x-4).
Only neighbors in (S) contribute positively, so (x) has at
least (d_x-4) neighbors in (S). Thus (|S|ge18), and if
(|S|=18) every vertex in (S) is low.

Write (n=|S|, l=#{	ext{low vertices in }S}), and (h=n-l).
The high subgraph on (S) has minimum degree at least (18-l).
Use the established [bipartite-base geometry](../2026-12-05-order-192-strong-short-dual)
of the high graph, with base maximum degree 14. If (h>0) and
(lle4), set (t=18-l). In the base edge subgraph for these (h)
vertices, the endpoint degrees of each edge sum to at least (t+2).
An incident base vertex of degree (a) has (a) neighbors, each
of degree at least (t+2-a). The incident edge sets at those
neighbors are disjoint on their bipartition side. Hence
(hge a(t+2-a)). Since (t-12le ale14), the concave quadratic
is at least (14(t-12)=84-14l). Thus (n+13lge84).
For (nge19) this implies the universally valid
(lgemin(5,max(0,lceil(84-n)/13ceil))): when (lge5)
or (h=0) the bound already holds.

The test applies to both sign classes of a ternary direction,
and to the negative class of a unit direction oriented so its
only extrema are positive. It is added to the exact low-count
intervals in the [capacity pass](../2026-12-05-order-192-rank5-dual-moment-capacity).
It excludes 262 of the 14,744 capacity survivors at cut one,
first pairing zero, and 11 of the 3,000 at cut zero, first
pairing −1. These are partial screens, not full closures.

Run `bash replay.sh` from a complete checkout. It regenerates
the input sets and checks all decisions plus 24 fixed sample
decisions with an independent Python implementation. Requires
C++17, Python 3, zstd, sha256sum and ordinary shell tools, with
no numerical solver.
