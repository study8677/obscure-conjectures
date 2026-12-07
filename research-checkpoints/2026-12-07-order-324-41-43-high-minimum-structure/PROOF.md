# Structural consequences of the minimum high degree in the degree-41/43 row

Work in the order-324 degree-41/43 rank-five row. There are 172 highs, 152 lows, and the frame (Q=45I-L) has positive eigenvalues 45,41,9. The total projection cost is (36/5), high-component rank budget is 84, and the number of positive modes above nine in the high block is at most six, as in the [component budget](../2026-12-07-order-324-41-43-large-bipartite-base/PROOF.md). By the [adjacent-pair and triangle bounds](../2026-12-07-five-spectral-rows-high-minimum-degree/PROOF.md), every high has at least 24 high neighbors, and the triangle count at a high with h high neighbors is (640+h). The high–low common-neighbor bounds are 24 for nonadjacent pairs and 27 for adjacent pairs, using the PSD matrix (Q^2-9Q) with diagonals 29 and 21. High–high adjacent pairs share at most 34 graph neighbors; the clique of highs incident to a base site has order at most 36. We also use the [ordinary-site intersection bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md): with effective degree at least ten at one site, the pair shares at most one outside base neighbor.

## Ordinary bipartite bases have a side of at most six sites, all of degrees 25–27

A base edge between degrees (d,e) has high induced degree (d+e-2≥24), so each base edge meets a site of degree at least thirteen. Suppose a site on a side of size a has degree d between thirteen and twenty-four. Its neighbors have degrees at least (26-d). Counting two-step paths through them and using the intersection bound, there are at least (d(25-d)) distinct other sites on its side, so (a≥1+d(25-d)), and the other side has size (b≥d). The projection cost (ab/(a+b)) is increasing in each variable. The exact replay shows it is above (36/5) even with these lower bounds, throughout (13≤d≤24). Thus every base site has degree at most twelve or at least twenty-five, and every edge meets one in the latter class.

This latter class cannot occur in both sides, as then (a,b≥25) would give cost at least (25/2>36/5). Since the base is connected and every edge meets this class, one side consists entirely of these sites. Its size is at most six: the signless Laplacian of the base minus (9I) is strictly positive on its site-coordinate subspace, which has diagonal degrees above nine. The one extra zero eigenvalue from the incidence space does not count as a positive eigenvalue above nine. Hence each site on that side charges one of the at most six high-block modes. In fact the same bound on the sum of these side sizes holds over all ordinary bipartite components.

Each of the sites of degree at least 25 has at most five nonprivate neighbors. Each nonprivate neighbor uses another site in its side, and no other site can be used twice by the intersection bound. Therefore any such root has a private graph high in its incident-edge clique, meaning an edge to a degree-one opposite site. This private high has no high neighbors outside the clique.

Suppose the clique has size s≥28. A low with b neighbors there has squared projection (b-b^2/(s+1)≤4). This forces (b≤4) or (b≥s-3) since the concave quadratic on (5≤b≤s-4) is greater than four at its endpoints. A non-universal low has (b≤24): otherwise an unselected high shares more than 24 highs with it. A universal low requires (s-1≤27) by the adjacent high–low bound. Thus for s≥29 every low is sparse, and for s=28 the only dense possibility is a universal low. At s=28 there is at most one universal low, because any two would share 28 highs, above the [low common-neighbor bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md) of 22.

At a private high in the s-clique there are (s-1) high neighbors and (44-s) low neighbors. Its triangle count required is (639+s). A sparse low can contribute at most three mixed-high/low triangles, and a universal low at most (s-1). Hence the total is at most
[
 inom{s-1}{2}+3(44-s)+inom{44-s}{2}+
 egin{cases}s-4 & s=28,\0 & sge29.end{cases}
]
For every (28≤s≤36) this is strictly below (639+s), by the exact replay. So the large sites have only degrees 25–27. As each ordinary high edge has exactly one endpoint on this side, ordinary bipartite components contribute at most 27 highs per site charged to the mode budget.

## No ordinary nonbipartite component

Such a base has rank and size r≤16 by the [half-integral obstruction](../2026-12-07-order-324-41-43-large-bipartite-base/PROOF.md). Its edge degree sums are at least 26, so it has a site of degree (13≤d≤15). Its effective degree in any pair is at least twelve, hence it shares at most one base neighbor with every other site. Every neighbor of this site has degree at least (26-d), so there are at least (d(25-d)) different endpoints of two-step paths other than the starting site. This exceeds (r-1≤15), impossible.

## No petal component

Use the [petal representation and rank bounds](../2026-12-07-order-324-41-43-large-bipartite-base/PROOF.md): the owner-side and opposite-side sizes are a,b, the number of petals is k, the rank is (r=a+b+k≤16), and (r≤13) if a=1. A petal high at owner i has induced high degree (D_i-2), where (D_i) is the ordinary base degree of i plus twice its own number of petals (its paired twin is not adjacent). Thus (D_i≥26) at every owner. If a=1 then (D_i≤b+2k≤2(r-1)≤24), contradiction. If a≥2 then (D_i≤b+2k≤32-2a-b). Therefore a=2 and (b≤2). Each owner would need at least twelve petals to reach 26, whereas (k≤13), so there is only one actual owner. The other site of the owner side has no petals there, and has some ordinary edge by base connectivity. On that edge the two ordinary endpoint degrees are at most two and two, and neither endpoint has petals; its high-induced degree is at most two. That contradicts the minimum of 24.

These constraints are about component types in this row, not about the entire candidate spectrum.
