# Triangle counts exclude the 220-vertex degree-50/53 spectrum

There are 128 degree-53 highs with positive Laplacian roots
5,44,55 of multiplicities 2,51,166. The
[arithmetic and host screen](../2026-12-05-orders-216-220-screens/PROOF.md)
shows that the high graph has a generalized-line representation
with exactly three large hosts, each of weight at most 44.
Every ordinary base edge has one large and one small endpoint,
and all attachments are at large hosts. A small base endpoint
has weight A≤3 since it has only distinct large neighbors
and no attachments. Each large host of weight B contributes
exactly B highs, counting ordinary incident edges once and
attachment pairs twice. Thus 40≤B≤44.

The same projector calculation gives high-high edge codegree
cap 42 and mixed-degree bound k≤12. The cubic diagonal gives
T=1053−3k/2 triangles at a high, so k is even.

Suppose a high is ordinary, with endpoint weights A and B.
Then k=55−A−B. Among its high neighbors there are at most
binom(B−1,2)+binom(A−1,2)+(A−1) edges: at most the two
internal clique bounds, and at most one cross incidence per
small-side neighbor, from a common base leaf. This still
overestimates if the large host has attachments.

Every one of its B−1 large-side neighbors shares at least B−3
highs with the mark. Indeed a second ordinary high sees all
other B−2 hosts' vertices, and an attached high may miss its
one opposite mate. The edge codegree cap therefore permits
at most 42−(B−3) common lows with each large-side neighbor.
The A−1 small-side neighbors share at most k lows each.
Thus triangles involving one other high and one low are at
most (B−1)(45−B)+(A−1)k. Those involving two lows are at most
binom(k,2). The sum of all three upper bounds is strictly below
1053−3k/2 for all seven admissible (A,B,k) rows, as checked by
the script. So no ordinary high is possible.
 
If only attachments remain, each occupied host has even weight
B, and its high vertices have high-only degree B−2, which
is even. But their full degree is 53 and k is even, so their
high-only degree must be odd. This final contradiction excludes
the spectrum.
