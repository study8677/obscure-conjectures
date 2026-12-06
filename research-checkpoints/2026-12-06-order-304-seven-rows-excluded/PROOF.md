# Order 304: seven more rows excluded

Start with the eleven order-304 rows in the [rank-one residual ledger](../2026-12-06-orders-302-306-rank-one/PROOF.md). Five are closed by the same [marked high neighbor and cut screen](../2026-12-06-orders-297-300-marked-high-exclusions/PROOF.md) (all have (c-h=2) and the integral-center restriction used there). The exact replay includes the input row and the exhausted cases for each. A false return is not used as an exclusion.

The two remaining least-root-one rows close using the [order-301 projector bound](../2026-12-06-order-301-excluded/PROOF.md), with widened endpoints. Let (d<h) be the degrees, (H) the number of highs, and (a=1<b<c) the roots. Write
[
 z=bc/n,quad S=(b-1)(c-1),quad P=(L-bI)(L-cI)-zJ.
]
Here (z) is integral in both cases. As before, (Pmathbf1=0), (P^2=SP), (LP=P). Its diagonal values are (D_L,D_H), and a mixed pairing is at most (W=lfloorsqrt{D_LD_H}floor). In each case (D_Lle Wle D_H). On a nonedge, (P_{ij}) equals codegree minus (z). On an edge not between two highs the correction to codegree minus (z) is (b+c-d_i-d_jge0). Any high edge must have a nonnegative pairing since all its other neighbors contribute at most (D_H) apiece, and their total must be ((h-1)D_H). Thus the uniform lower bound is (-z).

For high columns take upper endpoint (U_H=D_H), for low columns (U_L=W). On an anchor row of diagonal (D) the total slack (sum_j(P_{ij}+z)(U_j-P_{ij})) is at most
[
 z(HD_H+(n-H)W)-SD+(D_H-W)z(n-H),
]
by the row sum and (sum_{j	ext{ high}}P_{ij}le z(n-H)). For two distinct vectors let (Delta) be their squared distance. In a column of type (k), the integer pairing difference has magnitude at most (w_k=lfloorsqrt{Delta D_k}floor). The concavity inequality from order 301 bounds its squared difference by (w_k/(U_k+z-w_k)) times the two slacks in that column, whenever the denominator is positive. Sum using the maximum ratio over column types and compare with the exact squared difference sum (SDelta). The replay checks every pairing in the claimed forbidden intervals.

## Degrees 34/36

The diagonal values are 22, 24. For different high vectors the pairing is at most 11; for mixed vectors it is at most 12, by the checked slack bounds. At a high vertex the budget of deficits from 24 is 24. If there are two external neighbors (not in its identical-vector high class), both must be lows pairing 12, and all 34 other neighbors are identical highs. The vector equation (LP=P) would then give (q_1+q_2=p) for these two low vectors and the high vector. Taking norms forces their dot to equal ((24-44)/2=-10), below (-z=-4). So every high must have exactly one external neighbor: zero would exhaust no deficit. Its identical-vector class is then 35-regular. Every such class has even size, contradicting the odd total 97.

## Degrees 51/54

The diagonal values are 24, 27. Pairings to a high from a nonidentical high or a low are at most 13 by the checked slack bounds. Each external neighbor costs at least 14 of the deficit budget 27, so each high has exactly one, and its identical-vector class is 53-regular. For any two highs in the same class, their pairing 27 implies codegree 39 on an edge and 36 on a nonedge. The number of common neighbors within the class cannot exceed the total codegree. In a class of size (m), summing internal codegrees over all other members from one vertex gives
[
 53cdot52le53cdot39+(m-54)36,
]
so (mge74). The high vectors span dimension at least three: their frame operator has trace (200cdot27>2S), but its eigenvalues are bounded by (S) since it is a partial sum of the full frame (SI). Thus there are at least three classes, requiring at least 222 highs, more than 200.

The four residual rows are kept in the certificate. This step does not exclude order 304.
