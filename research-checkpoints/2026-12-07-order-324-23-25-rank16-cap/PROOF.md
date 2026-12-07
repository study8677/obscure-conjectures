# Rank-16 ordinary nonbipartite components have at most 68 highs

Use the [order-324 degree-23/25 row](../2026-12-07-order-324-23-25-component-caps/PROOF.md). The full Gram sum divided by 27 is denoted by U. In the site coordinates of an ordinary nonbipartite high component it is the vector with every entry one half. In rank 16 every strictly half-integral low projection has all coordinates ±1/2, with no residual, since the low norm squared is four. The dot with U is one, so exactly six coordinates are negative. Their sites form an independent set. There is at least one such low: otherwise the sum of projections at each site would be integral, not 27/2.

Fix one of these lows a, write J for its six negative sites and P for the ten others, and write δ for the missing J–P edges. The earlier triangle bound gives at most 20 edges on P, hence m≤80−δ for the base edge count m, which is the number of high vertices in this component. Suppose m≥69; then δ≤11 (the uniqueness argument below in fact only needs δ≤13).

## At most one strictly half-integral low when δ≤13

Any other strictly half-integral low has negative set K of size six. Two such lows have full dot either zero or one, with no residual outside these coordinates. Their dot is |J∩K|−2, so |J∩K| is two or three. Since K is independent, all pairs in (J∩K) × (K∖J) are missing cross edges, a rectangle of size eight or nine.

If there were two other such lows with sets K and L, their corresponding missing rectangles overlap in at most two pairs: the row and column overlaps have nonnegative sizes r,s with sum |K∩L|≤3, so rs≤2. The union needs at least 8+8−2=14 missing edges. Thus there are at most two strictly half-integral lows including a. Their number must be odd: at each site twice the full coordinate sum is 27; the high and integral-low contributions there are even, and each half-integral low contributes an odd integer. Hence a is unique.

## Each negative site must miss a cross edge

For any site i in J of base degree d_i, the other lows' integral coordinate sum at i is 14−d_i: the highs contribute d_i and a contributes −1/2, while their total is 27/2. In particular a negative site with degree ten has some integral low b positive at that site. All coordinates of b on P then have to be nonpositive, because b pairs to a bit (zero or one) with each incident high edge. Every site of J has a neighbor on P (the base is connected and J is independent), so all its b-coordinates on J must be nonnegative, using those same bit constraints. Thus b has negative dot with a, contrary to the allowed bits. No negative site has degree ten, and each misses at least one edge.

## A negative site missing just one edge is also impossible when δ≤13

Since each of the other five sites of J misses at least one edge, any site misses at most δ−5≤8. In particular all J degrees are at least two. If i misses only y in P, then d_i=9, so the other lows' integral coordinates at i sum to five. For each low b with positive coordinate at i, that coordinate equals one: a coordinate at least two uses all its squared norm, and would then give a bit at least two with any incident high edge. Every P coordinate aside from y is nonpositive by adjacency to i. Any J coordinate of b that were negative would need every neighbor on P to have a positive coordinate; there is at most one candidate y, contrary to degree at least two. Thus the J coordinates are nonnegative. Also b_y≤1 since b already has a positive coordinate at i and squared norm four. The nonnegative dot with a now forces the sum of P coordinates to be at least the sum on J, hence both sums equal one. The only nonzero b-coordinates in the base are therefore unit entries at i and y.

At least five distinct lows must have that projection, since the integral coordinate sum at i equals five and each positive coordinate there equals one. Each has residual squared norm two. The common projection has squared norm two, so distinct residuals have dot at most −1 (the full dot is at most one). The squared norm of the sum of k such residuals is at most 2k−k(k−1)=k(3−k), which is negative for k≥4. This is impossible.

Consequently all six negative sites must miss at least two edges when δ≤13, giving δ≥12. This contradicts δ≤11 for m≥69. We conclude m≤68, with no condition on its number of positive modes. This eliminates no entire spectrum by itself.
