# A cap of 40 for ordinary nonbipartite rank 12 in the order-325 degree-36/37 row

Use the [ordinary nonbipartite coordinate setup](../2026-12-07-order-325-nonbipartite-rank-caps/PROOF.md) and the [even](../2026-12-07-order-325-even-rank12-cap46/PROOF.md) and [odd](../2026-12-07-order-325-odd-rank12-cap46/PROOF.md) caps of 46. The full Gram frame (F) on the span of the vertices has minimum eigenvalue 9. Low vectors have norm squared 3, distinct vertices have inner product in ({0,1}), and every low pairs to 1 with the common vector (P). In the 12-dimensional ordinary nonbipartite component, the highs are sums of two different site unit vectors and the projection of (P) has all coordinates (1/2). Every low projection is integral or strictly half-integral, and there is at least one strictly half-integral low. Every such low is fully in the component, with each coordinate of magnitude (1/2) and four negative sites.

## Duplicate norm-two projections violate the frame bound

Suppose two lows have the same integral projection (a) of squared norm 2. Their residuals have norm 1, and because their base dot is 2, their residuals must be opposite, say (x,-x). Any other low with integral projection (b) pairs with these two lows by the values (langle a,b
anglepmlangle x,b_{
m res}
angle). The average (langle a,b
angle) is an integer, so the two bits must be equal and the residual dot must be zero. Half-integral lows have no residual, and the highs in this component have none either. Highs in other components are orthogonal to this component, so their dots with the two lows are opposite; again both bits must be zero. It follows that (Fx=2x). Also (x) is in the full span as half the difference of the two lows. This contradicts the minimum eigenvalue 9. Thus each integral projection of squared norm 2 can be used at most once.

## Neighbor types for one fixed half-integral low

Fix a half-integral low (w). Write (J) for its four negative sites and (I) for its eight positive sites. There are no base edges inside (J). Let (e) count base edges inside (I), let (q) count base edges across (J,I), and let (m=e+q). Exactly (e) highs neighbor (w), so (e) is even by the [parity restriction](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md). The even order (m) then gives (q) even.

An integral projection has coordinates in ({-1,0,1}). Three nonzero coordinates would exhaust the low norm and pair to an odd half-integer with (P), not to 1. Thus an integral neighbor of (w) has exactly two marks of matching signs with (w), and its squared projection norm is 2. Two positive marks must occupy a missing base edge within (I), giving at most (28-e) types. Two negative marks would force each marked site's neighbors to be positively marked to avoid negative edge bits, which is impossible in a connected base with no positive marks. A mixed pair is possible only with a degree-one site of (J) marked negatively and its unique neighbor in (I) marked positively, again because each neighbor of a negative mark must be positively marked. If (l) is the number of degree-one sites of (J), uniqueness of each projection therefore bounds the number of integral low neighbors by (28-e+l).

If (w') is a half-integral neighbor of (w), its negative four-set shares exactly two sites with (J), since the dot of two half-integral lows is (3) minus half their negative-set symmetric difference size. The other two sites of the four-set lie in (I). All four cross pairs between these two (J)-sites and two (I)-sites must be missing base edges. No two distinct half-integral lows have the same negative set or have negative sets sharing three sites, since they would pair to 3 or 2. In particular, for a fixed pair of (I)-sites, the eligible (J)-pairs of neighboring half-integral lows must be disjoint, giving at most two such lows. Let (h) denote the number of half-integral neighbors of (w). Its 36 total neighbors require (h+lge8), since it has (36-e) low neighbors.

## Dense cross cuts: at least 20 base edges across

Assume (qge20), hence the missing cross graph has (M=32-qle12) edges. Count each of the (h) half-integral neighbors as a rectangle of four missing cross edges. For a fixed missing cross edge ((i,j)), any rectangles using it must have distinct other (J)-sites and distinct other (I)-sites, since otherwise two negative sets would share three sites. Thus an edge is used at most three times, and an edge used three times must have both endpoints of missing cross degree at least four. Call the number of missing edges with these endpoint degrees (t). Then (4hle2M+t).

There are at most three columns (sites of (I)) of missing cross degree four. With three, all 12 edges are in those columns and every row (site of (J)) has degree three, so (t=0). With two, there are at most four additional missing edges; each row begins with degree two, so at most two rows can reach degree four and (tle4). With one such column (tle4); with none (t=0). Thus (hle7). If (l=0), this contradicts (h+lge8).

If (l>0), the base parity is odd. Every site of (J) has odd degree at most 7, so (qge20) gives (lle1) by (qle28-6l). The corresponding row of the missing cross graph has degree seven. With (Mle12), there cannot be two full columns, since the other three rows would need at least six missing edges besides the seven. There can be at most two rows of degree at least four, since the row of degree seven leaves at most five edges in the other rows. Thus (tle2), and (4hle26) gives (hle6); again (h+l<8).

## Sparse cross cuts: at most 18 base edges across

Suppose (mge42). The sum of base degrees at (I) is (2m-q). The even-base site bound 8 from the coordinate setup forces (qge 2m-64ge20) if the parity is even. Thus it remains only to check odd parity with (qle18). Every positive site's base degree is at most 9, and one participating in a half-neighbor's negative set needs missing degree at least three in the full complement, hence odd base degree at most 7. If (k) positives have degree at most 7, then (2m-qle72-2k), so (2kle q-12). The two-half-neighbors-per-positive-pair bound gives (hle 2inom{k}{2}). Also (qle28-6l) always, so (llelfloor(28-q)/6
floor). The only even values of (q) here are (12,14,16,18); the upper bounds on (h+l) are (2,2,4,7), respectively. All contradict (h+lge8).

This rules out (mge42). Because (m) is even, (mle40). This is a component bound only.
