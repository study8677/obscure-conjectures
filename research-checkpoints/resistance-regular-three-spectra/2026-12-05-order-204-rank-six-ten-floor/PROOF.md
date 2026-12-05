# Excluding eight low neighbors at order 204

The assumed graph has the degree-21/22 rank-six spectrum in the
README. Use the definitions and exact codegree formulas in the
[previous floor proof](../2026-12-05-order-204-rank-six-eight-floor/PROOF.md).
Every high vertex has even \(k\ge8\), where \(k\) counts its
low (degree-21) neighbors. A high vertex has \(150-k/2\) triangles.
In its integral \(B\)-frame a high has norm squared 10,
a low norm squared 7; the neighbor deficit at a high is 30
and mixed edges cost at least two. Edge codegree caps are
15 and 12 for high and mixed edges, respectively.

## Generalized line components

At \(k=8\) the high degree is 14, so the marked vertex \(v\)
is not an attachment vertex (that would require weight 16
at an attachment host). Its base endpoint weights \(a\le b\)
sum to 16. It needs at least \(146-8\cdot12=50\) internal
triangles. The usual endpoint-star triangle bound gives only
1/15, 2/14, 3/13, 4/12, 5/11, and 6/10. Each base edge
has weight sum at most 16, and at least ten. A common base
neighbor of the two endpoints has weight at most \(a\),
so none is possible for \(a\le4\). At 5/11 a common neighbor
would have weight five, and its edge to the small endpoint
would have \(k=14\). Such a high vertex has codegree at least
13 on every high edge, by its total slack of two. But its
edge to \(v\) would share at most four high and eight low
neighbors. Thus 5/11 has no crossing triangles either.

For \(a=4,5\), every small-star high neighbor shares with
\(v\) at most \(a-2\) high and at most eight low neighbors
(no attachment at that small endpoint). Its \(B\)-product is
at most \(a+1\). The \(a-1\) such neighbors consume at least
\((a-1)(9-a)\) deficit, more than the 14 available after
the eight mixed edges. It remains to treat four pairs.

**1/15.** The high component is a clique on 15. Each high
has 91 internal triangles and needs 55 more. Any high pair
shares at most two lows, and if their \(B\)-profiles differ,
at most one. At any high, the 14 pairs to its high neighbors
and the edges among its eight lows provide at most \(28+28\)
mixed triangles. With 55 required, each high has at most
one different-profile high neighbor. Thus the entire clique
has one profile (every profile class would have at least
14 vertices), and every pair shares exactly two lows.
The marked lows induce \(K_8\) minus one edge. A low
neighbor \(x\) sees \(r\) highs in the 15-vertex star, so
its codegree with \(v\) is at least \(r-1+6\), giving
\(r\le7\). Its squared \(G\)-projection onto the star
is \(r-r^2/16\), by inverting the star Gram \(I+J\).
The norm budget three therefore gives \(r\le4\).
But summed over the eight marked low neighbors, \(r\)
must total \(8+14\cdot2=36>32\).

**2/14, no attachments.** The analogous projection bound
is \(r-r^2/15\le3\), so \(r\le4\) or \(r\ge11\).
A large-star pair shares at most three lows and the small
star contributes at most eight mixed wedges. Internal
triangles number 78, so at least \(68-39-8=21\) edges
are needed among the eight lows. A low with \(r\ge11\)
has degree at most two in that set, because its codegree
with \(v\) is at least \(r-1\) plus that degree. Two
such lows would forbid at least nine of the 28 edges,
so there is at most one. If none, mixed triangles total
at most \(24+8+28=60\). If one has \(r=R\) and degree
\(d_x\) there, they total at most
\((R+20)+8+(21+d_x)\le62\) since \(R+d_x\le13\).
Either violates the required 68.

**2/14 with attachments.** Opposite attachments have
12 common high neighbors; their nonedge codegree cap 12
makes their low-neighbor sets disjoint and their
\(B\)-profiles equal. Use the base-coordinate realization
with star center coordinate \(p_b\) of a low vector.
Its two products with any opposite attachment pair are
0/1 and sum to \(2p_b\), so \(p_b\) is zero or one
half (one would mean a shared low). Let \(T\) be the
lows with \(p_b=1/2\); this same set splits between
the two members of every opposite pair. If there are
\(A\) attachment pairs, a marked low in \(T\) has
squared norm at least \((16-A)/4\) on the two star
centers, ordinary leaves and auxiliary coordinates:
each of those \(16-A\) coordinates has magnitude one
half. Thus \(A\ge4\) if such a low exists.

Let \(s=|T\cap N_L(v)|\). Opposite attachments have
the same profile and the same high common count with
\(v\), namely 11. They share \(s/2\) lows each with
\(v\), so \(s\) is even and their product with \(v\)
is \(6+s/2\). If \(s=0\), the \(2A\) attachments
alone exceed the high deficit budget 14 after mixed
edges. If \(0<s\le6\), then \(A\ge4\) and those
attachments use at least eight deficit. The one neighbor
\(y\) at the small endpoint uses at least seven more
(their common high count is zero and low count at most
eight). Again this exceeds 14. Hence \(s=8\) and all the
attachments share \(v\)'s profile. Every ordinary edge
in the weight-14 star similarly has other endpoint
weight two, by the weight-sum bound and even parity,
so all 14 edge and attachment vertices there share one
profile.

Put \(l=|N_L(v)\cap N_L(y)|\). Then
\(B_{vy}=l-5\). The high vertex \(y\) meets only
\(v\) in the big star: meeting another ordinary edge
would require a common base neighbor, and it has no
adjacency to an attachment. So with an attachment vertex
it has exactly one high common neighbor, namely \(v\),
and its total codegree is \(B_{vy}+2=l-3\). Its low
common count with each of the opposite pair is \(l-4\).
As those two low sets partition \(T\) and
\(N_L(v)\subseteq T\), this gives \(l\le2(l-4)\),
so \(l=8\) and \(B_{vy}=3\). In the \(B\)-frame,
the entire sum of the eight low neighbors of \(v\) is
\(6v-y\): all 13 other large-star neighbors equal \(v\),
and the total neighbor vector sum is \(19v\).
All eight are also neighbors of \(y\), and their total
product with \(y\) is \(6\cdot3-10=8\). They already
cost \(80-8=72\) deficit at \(y\), impossible.

**3/13.** Let \(r,s\) be a marked low's number of
neighbors in the large and small stars, each including
\(v\). The two stars share only the marked root and
have no shared leaves. Their center coordinates sum to
one. Minimizing the coordinate norm over the center
potential gives
\[
 \|\mathrm{projection}\|^2=
 (13-r+s)(r+3-s)/16\le3 .
\]
Indeed with large-center potential \(p\) the sum of
squares on the centers and all ordinary leaves is
\((13-r+s)p^2+(r+3-s)(1-p)^2\). Thus either
\(r\le s+1\) or \(r\ge s+9\). In the first case the
number \(r+s-2\) of high common neighbors is at most
five. In the second the low uses at least nine wedges in
the big star. The 12 big-star pairs share at most four
lows each, so at most five of the eight lows are of the
second kind. If there are \(t\) such lows, use the
mixed-edge codegree cap 12 on each, subtracting its
induced degree among the eight lows to bound its high
common count. Summing high common counts and adding
the induced low edges gives an upper bound
\(12t+5(8-t)+\binom{8-t}{2}\le78\) for \(t\le5\).
The required mixed triangle count is \(146-67=79\).

**6/10.** Internal triangles are at most 51, so there
must be at least 95 mixed triangles. Their mixed-edge
codegree total is at most 96, so at least seven of the
eight low neighbors of \(v\) have product eight with
it. At least four common base neighbors of the
endpoints are required to reach the internal lower
bound of 50. Choose such a neighbor \(w\); its
weight is 4 or 6 by the weight sum and parity bounds.
The edge \(y\) between \(w\) and the small endpoint
has at least 12 lows, and shares exactly five highs
with \(v\) (four at the small endpoint, plus the
crossing edge). Write \(l\) for its common low count
with \(v\). Then \(B_{vy}=l\le8\). For any common
low \(x\) with \(B_{vx}=8\), projection onto the
direction of \(v\) gives
\[
 B_{yx}\le 8l/10+\sqrt{(10-l^2/10)(7-64/10)}<8
\]
for each integer \(0\le l\le8\). Thus at least
\(l-1\) of its mixed neighbors spend one above their
baseline deficit two. Together with the edge to \(v\)
this costs at least \((l-1)+(10-l)=9\) above baseline
at \(y\); its available budget after at least 12 mixed
edges is at most six. This contradiction completes all
generalized-line cases.

## Exceptional components

The modified exact
[slice and low-mask test](../2026-12-05-order-204-rank-six-eight-floor/PROOF.md)
uses 14 high neighbors, eight lows and 146 total triangles.
The E8 low projections have residual vectors of norm one.
Their integer products are 0 or ±1: exact residual Gram
realizability is a partition into mutually orthogonal signed
groups. When adding a low, choose either a new group or
either sign in an existing one; this uniquely specifies all
its residual products. The E7 calculation uses integer-scaled
Schur steps instead. The accompanying ledger excludes every
case in both types, proving the ten-neighbor floor.

## The ten-neighbor case must occur often

Write \(K\) for the total number of mixed edges. The indicator
of the 112 high vertices, minus its mean times the all-ones
vector, has squared norm \(112\cdot92/204\) and Laplacian
quadratic form \(K\). The largest Laplacian eigenvalue is 24,
so \(K\le24\cdot112\cdot92/204=20608/17\). Every high
has an even number of low neighbors, giving \(K\le1212\).
If \(z\) highs have exactly ten low neighbors, then all
others have at least twelve, hence \(K\ge1344-2z\). It
follows that \(z\ge66\).
