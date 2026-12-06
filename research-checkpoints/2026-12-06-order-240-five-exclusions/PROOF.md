# Five exact order-240 exclusions

## Rank-three checks

The [previous Gram method](../2026-12-05-order-225-six-exclusions/PROOF.md) certifies the following rows of the [roster](../2026-12-05-orders-236-240-screens/certificates/roster.txt):

|Degrees|Roots|Highs|Basis selected from|Gram bases|
|---|---|---:|---|---:|
|27/28|6,20,30|28|lows only|12|
|43/46|2,40,48|74|all vertices|1100|
|44/45|2,40,48|222|highs only|51|

In the first row the scale is two, norms are 7,19, and S=672. The high complement has trace 28·19=532<S, so the low frame has determinant at least S²(S−532). In the second row scale is one, norms 20,26 and S=1748; the determinant of the full frame is S³. In the last row scale is one, norms 20,22 and S=1748; the low complement has trace 18·20=360<S, so the high frame has determinant at least S²(S−360). Cauchy–Binet divided by the respective numbers of triples yields minimum Gram determinants 41, 2348 and 2358. The exact code enumerator uses the correct basis replacement bounds for each choice. Every Gram listed has an exact certificate, covering all three rows.

## Two structural exclusions

For the two other rows with degrees 27/28 and roots 6,20,30, the high populations are 84 and 140. The high edge and nonedge codegree caps are 18 and 12, and the mixed-edge cap is 13. The least-root projector gives a deficit budget that bounds the mixed degree by 14. The exact triangle count is (447−k)/2 at a high of mixed degree k, so k is odd, at most 13. The high degree is at least 15. Attachments and E6 therefore cannot occur; E8 fails the [integral-center argument](../2026-12-05-order-225-six-exclusions/PROOF.md) because the high population exceeds 36. An E7 component, if present, has every high degree equal to 15: the degree is odd and at most 16.

An ordinary high with base weights A,B has A+B=30−k, odd. Thus every ordinary base component is bipartite by parity of endpoint weights. The mark's exact high triangle count is C(A−1,2)+C(B−1,2). For each adjacent low use the [two-clique projection formula](../2026-12-05-order-230-two-high-populations/PROOF.md) with norm square three, and cap r+s≤13, for the numbers r,s of selected highs in the two star groups. Summing over k lows gives two separate host capacity bounds: at most (J−1)·min(k,18−(J−2)) for a host of size J. The dynamic program computes all pairs of total group contributions within these bounds; it overapproximates actual low neighborhoods by allowing independent choices of each local mask. At least T−e−C(k,2) and at least 2(T−e)−13k one-low triangles are necessary. Only (k,A,B)=(13,1,16) passes. Thus the ordinary components are 16-cliques and every high of either type has exactly 13 mixed neighbors.

At 140 highs this already exceeds the total cut upper bound 1750. For 84 highs we additionally rule out E7. The sum s of a 15-regular induced E7 root set has product 17 with every selected root and squared norm 17N for N vertices. Here N is even, at least 16, and at most 28 by the rank-seven symmetric-tensor bound. Rotate s to the dominant chamber; its simple-root products are nonnegative integers, its inverse-Cartan coordinates must be integral since s belongs to the root lattice, and each coordinate is bounded by the exact diagonal norm bound. The finite census regenerates all 946 such possible directions. None of their level-17 root slices contains even N roots, regardless of further compatibility. Thus every high component would be a 16-clique. Their sizes cannot sum to 84. This excludes both populations.
