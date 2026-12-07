# Root-site pair intersections in the order-324 degree-23/25 row

Use the [order-324 degree-23/25 row and its Gram representation](../2026-12-07-order-324-23-25-component-caps/PROOF.md). Write F for the frame operator, the sum of outer products of all vertex Gram vectors, acting on their span. Its eigenvalues are 9,23,27; the vector (P) defined by dividing the Gram sum by 27 spans its 27-eigenspace. In an ordinary line-graph component, its high vertices are represented by (e_i+e_j) for the edges of the simple base graph. The base site's degree is at most 20 by the high triangle bound cited there.

Take two base sites (i,j), either on the same side in an ordinary bipartite base or any two sites in an ordinary nonbipartite base. The contrast (x=e_i-e_j) lies in the base incidence span, and is orthogonal to (P), whose coordinates at the two sites agree. Let (d_i,d_j) denote base degrees and (A_{ij}) their base adjacency. Define effective degrees (a=d_i-A_{ij}), (b=d_j-A_{ij}) and let (c) be the number of common neighbors of the sites. Then all (a,b) neighbors counted for the contrast are outside ({i,j}).

## At most one distinguishing low of each sign if c≥5

In the original vertex-index space the matrix (Q^2-9Q) is positive semidefinite. At any low its diagonal is (4^2+23-9\cdot4=3). For two distinct lows its entry is their number of common graph neighbors minus their adjacency indicator: this follows by multiplying (Q) using its diagonal four at a low and its off-diagonal adjacency bits. By the two-coordinate PSD inequality the entry is at most three. In particular any two distinct lows have at most four common graph neighbors.

If (c>0), the contrast dot of any low is a difference of edge bits at any common neighbor, so is zero or ±1. If it is +1, the low is adjacent to all (c) highs corresponding to edges from (i) to the common neighbors, and none of those from (j). For −1 the roles reverse. Thus if (c≥5), there is at most one low of each sign. Write (n=0,1,2) for the count. Pairing the total Gram sum with (x) gives (a-b+\sum \sigma=0), the sum of the distinguishing signs. If (n=0) or 2 then (a=b); if (n=1) orient so the lone sign is positive, giving (b=a+1).

## Exact second moment on the contrast

Write (H) for the high-only frame. Then (Hx) has entries (a,-b) at sites (i,j), and ±1 on the symmetric difference of their outside base neighborhoods. In particular (x^TFx=a+b+n) and (\|Hx\|^2=a^2+b^2+a+b-2c). Other high components are orthogonal to (x).

For each distinguishing low (w) let (L_w=\sigma\langle Hx,w\rangle). This is the signed difference of two sums of edge bits. For the positive sign (2c-b≤L_w≤a), since the common-neighbor edges contribute (c) and the numbers of other bits on the two sides are at most (a-c,b-c). For the negative sign (2c-a≤L_w≤b). Let (A_*) be the adjacency of the two distinguishing lows if there are two, and zero otherwise. Since their signs are opposite, their cross term in \(\|Fx\|^2\) is (-2 A_*). With each low's norm squared four, we obtain
`||Fx||² = a²+b²+a+b−2c + 2Σ L_w + 4n−2A_*.`
On the other hand (x⊥P) gives ((F-9I)(F-23I)x=0), so `||Fx||²=32(a+b+n)−414`. For (f(z)=(z-9)(z-23)), the equality becomes
`0 = f(a)+f(b)+a+b−2c + 2Σ L_w −28n−2A_*.`

The exact interval test in the replays enumerates (5≤c≤a≤b≤20), the three sign counts, and tests whether the resulting interval contains zero. It gives precisely these necessary possibilities:
- (a=b=9,c=9,n=0);
- (a=8,b=9,c∈{5,6,7},n=1) (the order of the two sites can be swapped);
- (a=b=8,c∈{5,6,7},n=2).

## Four common neighbors

When c=4, any two same-sign lows must be adjacent (otherwise they may share at most three graph neighbors). A same-sign group is therefore a clique, and its size is at most two, since any two already share four highs and may have at most four common graph neighbors. Write n₊,n₋ ∈ {0,1,2} for the counts and orient so n₊≥n₋, hence b=a+n₊−n₋. With n=n₊+n₋ the same second moment holds, but the within-sign pairs add n₊(n₊−1)+n₋(n₋−1) and the opposite-sign pairs subtract a number between zero and 2 n₊ n₋. Also each signed mixed term is at most min(a,12) for a positive sign and min(b,12) for a negative sign. A low cannot be adjacent to 13 edges at the same base site: those highs form a clique and would already give 78 triangles, more than its maximum 66. Using these bounds, the exact interval replay at c=4 gives only (a,b,n₊,n₋) = (8,9,1,0), (8,8,1,1), (7,9,2,0), (7,8,2,1), (7,7,2,2).

In particular a site of effective degree at least ten cannot share more than three neighbors with the other site. In a bipartite base, a pair in one side with maximum degree at least ten has degree sum at most the opposite side's size plus three. Also, if one side has size at most seven then no two sites of the opposite side share a five-subset of neighbors. Both consequences use actual degrees because same-side sites are nonadjacent.

## Unconditional caps for nonbipartite ranks 13–15

An ordinary nonbipartite base of rank (r) has (r) sites. If some site has degree (h≥11), then for any other site of degree (d), their effective degree sum is at most (r-2+3): the outside neighborhoods have union at most (r-2) and common size at most three. Hence (d≤r+3-h). For (r=13,14,15), the degree totals are at most (h+(r-1)(r+3-h)), strictly below twice each of the caps below.

If the base maximum degree is ten, let (q) be the number of degree-ten sites. Any two of these must be adjacent (otherwise their common count is at least (20-(r-2)≥7)), and after taking off their mutual edge they both have effective degree nine and at least five common neighbors. They must therefore have the same outside neighbors. The degree-ten sites form a clique with a common neighbor set (S) outside it, of size (11-q); all degree-nine sites must lie in (S), since a degree-nine site not adjacent to a degree-ten site would have at least (19-(r-2)≥6) common neighbors with it. Connectivity gives (q≤8): (q=11) would be an isolated clique, (q=10) forces its one common neighbor to have degree ten too, and (q=9) leaves its two common neighbors with degree exactly nine and no edges to the remaining sites. There are (w=r-11) sites outside the clique and (S), denoted (W). Each of (W) has no neighbor in the clique and at most three neighbors in (S) by the effective-degree-ten bound on its pair with a clique site. Therefore its degree is at most (w-1+\min(3,11-q)). The sum of all degrees is bounded by
`99+q+w(w−1+min(3,11−q)).`
The finite table gives maximum totals 115, 122 and 131 for ranks 13, 14 and 15, respectively.

It remains to check maximum degree at most nine. Among degree-nine sites, any nonadjacent pair in ranks 13–15 has at least five common neighbors, so its nine neighbors are identical. Equality of the full neighborhoods partitions the degree-nine sites into parts, with all edges between distinct parts and none inside a part. Every lower-degree site meets all or none of each part. In rank 13 the total is at most 117, giving at most 58 edges. In rank 14 reaching 63 edges requires all degrees nine, and each part would have size (14-9=5), impossible. In rank 15, reaching 66 edges requires at least 12 degree-nine sites. If there are 15, all parts have size six, impossible. If there are 14, their parts have sizes five or six, again impossible. If there are 13, their parts have sizes four to six, and the only partition is 4+4+5: the two smaller parts have no outside edges, and the size-five part has edges to just one lower-degree site. The other lower-degree site then has degree at most one, whereas both have degree at least seven. If there are 12, the remaining three all have degree eight and the part sizes lie between three and six. For a part of size (s), exactly (s-3) of the three lower-degree sites meet it. The total number of edges from the three to the twelve is at least 18. The only partitions with this capacity are 6+6 and 3+3+6 (finite check); in 6+6 every lower-degree site sees all twelve, impossible. In 3+3+6 the lower-degree sites see precisely the six-part and must make a triangle among themselves to reach degree eight. Any two then have effective degrees seven and at least seven common neighbors, impossible.

Thus the unconditional order caps for ranks 13,14,15 are respectively **58,62,65**. These are component results, not an exclusion of the entire spectral row.
