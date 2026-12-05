# Closing the generalized-line assembly at order 210

The last degree-27/28 candidate has 68 highs. Use the
[component census](../2026-12-05-order-210-high-components/PROOF.md)
and the
[E8 degree-15 exclusion](../2026-12-05-order-210-final-spectrum-k13/PROOF.md).
Every high component is generalized-line, and a high has induced high
degree 11, 13, or 15. In the ordinary base representation each edge
joins a small vertex of weight less than eight to a large host of
weight at least ten. Attachment pairs are possible only at large
hosts. There are exactly five hosts, of weights ten through fifteen.
Their vertex sets partition the 68 highs.

For reference, the common-neighbor caps are 19/14 for high-high
edges/nonedges and 15 for mixed edges. At a marked high with k low
neighbors there are (477−k)/2 triangles. Write e for the high-high
edges in its neighborhood, c for incidences between its high and low
neighbors, and l for low-low edges there. Then e+c+l is its triangle
count. For any j classified large lows, counting mixed-edge common
neighbors of those lows gives the upper bound
15j+s(k−j)+C(k−j,2) for c+l when every other low touches at most s
high neighbors of the mark. Here C(n,2)=n(n−1)/2. Low edges between
two large lows are double-counted in this upper bound.

## No attachment host

In the root representation of a generalized-line component, ordinary
edges are e_i+e_j for base endpoints i,j and attachment pairs at i
are e_i+e_f and e_i−e_f with their own leaf coordinate f. Low
projections into this coordinate space have squared norm at most
three and integer products zero or one with every high root.

An attachment host has odd weight b in {13,15}. The two opposed
vertices in an attachment pair have b−2 common highs, hence at most
14−(b−2) common lows. Each has at least thirteen lows, so there is a
low adjacent to exactly one of the pair. Its center coordinate at
the host is 1/2. All ordinary leaf and attachment coordinates at
that host are then half-integers, as are the center coordinates
including the center itself.

The odd host has at least one ordinary base edge, since attachment
pairs contribute even weight. Its small endpoint has even weight,
no attachments, and thus at least two ordinary edges. Another edge
at this small endpoint leads to a different odd large host b′≥11:
the base is simple, and ordinary endpoint weights have odd sum.
The shared small coordinate forces the second center and all its
incident coordinates to be half-integers as well.

If the attachment counts at the two hosts are A,A′, the coordinate
sets have sizes 1+b−A and 1+b′−A′. Only small ordinary coordinates
can be shared; their overlap is at most the smaller of b−2A and
b′−2A′. In particular the union has size at least
2+(b+b′)/2≥14, by bounding the overlap by the average. These
half-integer coordinates alone have squared norm at least 14/4>3.
Contradiction. Hence the representation is an ordinary line graph.

## No host of weight fifteen

Every edge at a weight-fifteen large host joins a small vertex of
weight two, since the endpoint sum is odd and at most seventeen.
For a marked edge, m=15, k=13, e=C(14,2)=91 and the mixed triangle
requirement is 141.

Let a low touching the mark have counts r_a,r_b in the two stars,
including the mark in each. In the root model its two center
coordinates sum to one. The prescribed leaf coordinates are
bits minus their respective center. Minimizing the squared norm
of these seventeen coordinates gives q−q²/17, with q=r_b+2−r_a.
Indeed the terms are q copies of p² and 17−q copies of (1−p)²
for one center p. Norm at most three forces q≤3 or q≥14.
Small lows have r_a+r_b−2≤3. Large lows touch at least twelve
big-star neighbors of the mark because r_b≥r_a+12.
The fourteen big-star columns each have capacity six by the
high-edge common-neighbor bound (common highs at least thirteen).
Thus at most seven lows are large. The mixed bound above is at
most 138, below 141.

## No degree-one neighbor at a weight-fourteen host

Such a marked edge has k=15, e=78 and needs 153 mixed
triangles. Each of the thirteen other star highs shares twelve
highs with the mark, hence at most seven lows. Thus c≤91.
For a low with r star incidences, including the mark, the star
projection norm is r−r²/15. Consequently r≤4 or r≥11.
Call the latter large; the former have masks of size at most three.
Each large contributes at least ten to c, so j≤9. The generic
mixed bound eliminates j≤5. Each large low has degree at most
5−(r−11) among the selected lows. If δ is the sum of r−11 over
the large lows and L is the number of edges between two of them,
then l≤5j−δ+C(15−j,2)−L. Together with c≤91 this eliminates
j=8,9.

For j=6, the generic bound equals 153, so there are no large-large
edges and every small mask has size three. Thus δ≤4. For j=7
the latter bound on l gives δ+L≤1. Consider the missing high
vertices in a large low's star incidences; they are among the
thirteen unmarked highs. If two large lows are nonadjacent these
omission sets must be disjoint. In fact their star projections
have product s−r₁r₂/15 at intersection size s. The residual
squared norms are 3−rᵢ+rᵢ²/15. A shared omission raises s to
at least r₁+r₂−14+1; at that value the product is strictly larger
than the residual product bound, for every feasible r₁,r₂ in
{11,12,13,14} (the arithmetic script checks this). Thus a shared
omission would force a nonzero full product.

With six large lows the disjoint omissions have total at least
18−4=14, too many for thirteen highs. With seven, the total is
at least 21−1=20 and at most one pair can overlap. That pair
can reuse at most three highs, so at least seventeen are needed,
again impossible. Hence every small neighbor of a weight-fourteen
host has degree three: these neighbors have odd weight and
the endpoint sum is at most seventeen.

## The two remaining partitions

With no weight fifteen the only five-host partitions are
(13,13,14,14,14) and (12,14,14,14,14).

For (13,13,14,14,14), a degree-three small neighbor of a
weight-fourteen host joins only even hosts, hence all three.
The even part of the base is therefore K_{3,14}. On this
rectangle, a low's incidence bits have the form x_i+y_j.
If the x_i are not all equal, their difference of magnitude
one forces all y_j equal, so the mask is row-constant.
Otherwise it is column-constant. At a mark in this rectangle
a row-constant low meets all fourteen big-star vertices.
A column-constant low touches r columns with 3r≤27, and its
squared projection norm is r−r²/17 (minimize the sum over
three equal centers and fourteen leaf coordinates).
Thus r≤3 and its mask among the marked high neighbors has
size at most (r−1)+2≤4. The number of full-star lows is at
most seven by the high-edge codegree cap. The mixed triangle
requirement is 232−C(13,2)−C(2,2)=153; the generic mixed
bound for j≤7 and s=4 gives at most 144. Contradiction.

For (12,14,14,14,14), small vertices have odd degree at
most five because there are just five hosts. Degree five
would use all hosts, and its sum with fourteen exceeds
seventeen. Thus small degrees are one or three, and every
degree-one small vertex attaches to the weight-twelve host.
Let u be their count. Since 68−u is a multiple of three
and u≤12, it is 2,5,8, or 11. There are w=(68−u)/3≤22
triple leaves. Each pair of weight-fourteen hosts shares
some triple leaf, since each has fourteen neighbors there.
The weight-twelve host has 12−u≥1 triple leaves, and
each such leaf also touches two weight-fourteen hosts.
Hence the base is connected and has D=5+w+u≥29 vertices.

For any low, use its orthogonal projection onto the span of
the base edge vectors. Its squared norm is at most three.
Since each edge product is integral and the base is connected
bipartite, large coordinates are p+n_i and small coordinates
are −p+m_j, for integers n_i,m_j and |p|≤1/2. Its projection
is orthogonal to the vector with +1 on the large side and
−1 on the small side. Put d=sum(n_i)−sum(m_j); thus Dp+d=0.
The squared norm is sum(n_i²)+sum(m_j²)−d²/D. If s integer
offsets are nonzero, then s≤12 since each such coordinate
has magnitude at least 1/2. Cauchy bounds this squared norm
below by s(1−s/D). For 4≤s≤12 this exceeds three. Thus
s≤3, and the same bound with the sum of squares shows no
integer offset can have magnitude at least two.

An offset −1 at a large host would require +1 at all of
its at least twelve small neighbors, which is impossible.
An offset −1 at a degree-three small vertex would require
+1 at all three adjacent hosts as well, exceeding the
support bound of three. Therefore a low touching a mark at
a weight-fourteen host either has offset one there, in which
case it touches every root of this host, or has offset zero
there. In the latter case its marked small vertex has
offset one, and all three vertices incident to that small
leaf are adjacent to the low. This uses one offset and
allows at most two other weight-fourteen incidences, so
the mask has size at most four. As in the first partition,
j≤7 full-star lows and s≤4 give at most 144 mixed triangles,
less than 153. Contradiction.

Both ordinary assemblies fail, completing the order-210
exclusion. The
[arithmetic roster](../2026-12-05-orders-210-215-arithmetic/README.md)
already excludes orders 211–214. The consecutive lower
bound is therefore 215, not a proof of the unrestricted claim.
