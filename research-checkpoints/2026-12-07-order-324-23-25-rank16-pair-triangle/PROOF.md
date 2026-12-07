# Rank-16 cap of 63 in the order-324 degree-23/25 row

Use the [cap of 64](../2026-12-07-order-324-23-25-rank16-signed-triangle/PROOF.md). We rule out m=64 edges for an ordinary nonbipartite rank-16 high base. Keep the notation a,J,P,e,δ for the half-integral low, its six negative and ten positive sites, the induced P edges, and the missing cross edges. Now δ=e−4≤16.

## Extend uniqueness and the triangle test by one missing edge

The argument with three missing rectangles (at least 18 missing edges) still gives H≤3 half-integral lows. Their number is odd, and the argument excluding a full-degree J site still holds using H≤3. If H=3, use the two rectangles with row sizes t,u∈{2,3}, with overlap of r rows and s columns. Their sizes are t+6 and u+6, and r+s≤3. Counting both the rectangle union and one missing edge for each J site outside their row union gives at least
`(t+6)+(u+6)−rs+6−(t+u−r)=18+r−rs ≥17`
because r(s−1)≤1 for r,s≥0 and r+s≤3. This contradicts δ≤16, so H=1.

The arguments excluding degree nine on J still hold with δ≤16. In detail, if the minimum J degree is at least two, the previous pair-projection argument applies unchanged. Otherwise the degree-one site z misses nine edges and among the other five at most two miss more than one cross edge each: at least three have degree nine and all five have degree at least seven. If y is the only neighbor of z, the previous proof forces all degree-nine sites to miss y. An integral low positive at such a site and negative at z must have unit entries +1 at that site and y, and −1 at z. It cannot have another negative in P, since that P site is adjacent to at least three degree-nine sites, more positive coordinates than fit in the remaining norm. As before the only fourth entry that restores an integral dot with a is a +1 on J, and there can be at most one such exceptional low. Thus any degree-nine site gets at most three pair-projection contributions and one exceptional contribution, fewer than its required five. This excludes the degree-one situation as well.

Hence every J site misses at least two edges, so δ≥12, e≥16 and every J site has degree at least four. Any integral low is nonnegative on J (a negative J entry would force at least four other nonzero entries). For e=17,…,20 rerun the signed-pattern arithmetic of the previous proof with type 3 ceiling binom(e−14,3), since δ=e−4. The replay again returns 63,68,75,80, each too high. We are left with e=16, δ=12, when each J site misses exactly two edges and has degree eight.

## No P column missed by all J sites

Assume for contradiction there is such a column y. For each i∈J, let z_i≠y be its other missed column; all z_i can agree (this would give two common missed columns). Consider any integral low b with positive entry at i. Its nonzero entries are ±1 and there are at most four: a lone +2 violates a high-edge bit and a lone −2 violates an incident edge bit as well. It is nonnegative on J, and its positive P entries are confined to {y,z_i}. The dot with a dictates that the P sum minus the J sum is zero or two. Consequently the entire base projection is one of the following:
- a pair of positive entries at i and one of y,z_i;
- four positives at i,j,y,z_i, with z_j=z_i;
- three positives at i,y,z_i and one negative at t∈P∖{y,z_i}.

A negative at t in the last case requires every J neighbor of t to have positive b-entry; i is its only possible positive J neighbor and is adjacent to t. Therefore z_j=t for every j≠i. In particular this last type can affect at most one site i: for two distinct exceptional indices, the other four indices would force the same repeated column t, contradicting that each exceptional index misses a different second column.

A four-positive projection at i,j,y,z_i leaves no residual, and conflicts with either allowed pair projection at i or j by a dot of at least two. Neither i nor j can have the negative pattern, since z_i=z_j. Also there can be at most one four-positive projection involving i (or j): any such projection shares the two P entries and therefore has forbidden full dot at least two with a different one. But site i needs integral sum 14−8=6, so the four-positive pattern is impossible.

For each of at least five nonexceptional J sites i, only its two pair projections remain. Each occurs at most three times by the previous residual bound. To achieve sum six, each must occur exactly three times. In a group of three identical pair projections, their residuals sum to zero and every full pair dot is one: the squared norm of the residual sum is at most zero, and equality forces all three upper bounds on pair dots to saturate. A low in group (i,y) has full dot one with each low in any distinct group whose pair shares one site, since its dots to that group average to one and are bits. It therefore has at least two low neighbors within its own group, twelve in four other groups using y, and three in group (i,z_i). It also has at least eight high neighbors from edges incident to i, so its degree is at least 25, beyond 23. This proves that no P column is missed by all J sites.

## Finish the triangle count

A low neighbor of a must have P sum minus J sum equal to two. With a negative on P it would have exactly three positive P entries and no nonzero J entries, forcing its negative column to have no J neighbors, now impossible. With a positive on J it would have exactly three positive P entries and cannot fit them into the two columns missed by that site. So all seven low neighbors of a have two positive P entries and nothing else in the base. For any fixed P pair with degree sum c, taking r=0,1,2,3 of this projection contributes at least r·c to triangles at a via common high neighbors, plus three triangles when r=3 because the three identical projections form a clique. These contributions and the wedge triangles have disjoint types.

The exact finite arithmetic runs the resulting multiplicity DP on each sorted ten-site degree sequence with sum 32 and at most 59 wedges. There are 497 sequences. The minimum of wedge count plus DP count is 61, greater than the required 59. Thus m=64 is impossible, and the cap is 63. The entire spectral row remains open.
