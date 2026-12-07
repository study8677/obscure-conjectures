# Star components in the order-324 degree-31/34 row have at most 20 highs

Use the [order-324 degree-31/34 rank-five setup and star cap of 24](../2026-12-07-order-324-31-34-star-and-e7-caps/PROOF.md). The Gram high norm squared is two and the low norm squared is five in (Q=36I-L); the frame eigenvalues are 9,33,36. The [triangle identity](../2026-12-07-order-324-31-34-odd-component-efficiency/PROOF.md) gives (2T=697+3h) at a high with (h) high neighbors, so high components are even. In particular it remains to exclude star sizes 22 and 24.

The ordinary star is a high-component clique. Its Gram matrix (I+{f J}) implies that a low with b neighbors in a clique of size s has squared projection (b-b^2/(s+1)≤5). The exact degree slots are:
- (s=24): each low is sparse with at most 6 clique neighbors or dense with at least 19;
- (s=22): sparse means at most 7 and dense means at least 16.

Any two lows share at most (11-A) graph neighbors, with (A) their adjacency: (Q^2-9Q) is positive semidefinite, its low diagonal is (25+31-45=11), and the entry for distinct lows is their common-neighbor count plus (A). This also limits common neighbors in any induced subgraph.

## Size 24

Two dense lows would share at least (2cdot19-24=14) highs, impossible. A high with only sparse low neighbors has at most (253+11cdot5+inom{11}{2}=363) triangles (respectively triangles through two highs, through one high and one low, and through two lows). Its required count is 383. Thus the single dense low must be adjacent to all 24 highs. Even then any high has at most (253+23+10cdot5+inom{11}{2}=381) triangles, still below 383.

## Size 22

Fix a high in the clique, with 21 high and 13 low neighbors. Its required triangle count is 380, and exactly 210 triangles use two more highs. Write t for the dense count among its 13 low neighbors.

If t=0, the upper bound is (210+13cdot6+inom{13}{2}=366). If t=1, the mixed triangles are at most (21+12cdot6=93). The induced graph on the low neighbors has at most 76 edges: if it had at least 77, it would be complete or missing just one edge, and an adjacent pair avoiding any missing edge's endpoints would have eleven common lows and the fixed high as an additional common neighbor, beyond the allowed ten. Thus the total is at most (210+93+76=379). In particular every high has at least two dense neighbors.

Since two dense lows share at most eleven highs, the sum of their clique neighbor counts is at most 33. Because each has at least sixteen, every dense low has size 16 or 17, and at most one has size 17. At a high with t≥2 dense lows the mixed triangles number at most (79+9t): each dense low contributes at most 15, plus one extra for the unique size-17 low if present, and each sparse low contributes at most six.

For an upper bound on triangles via two low neighbors, split the 13 low neighbors into t dense and u=13−t sparse. Write (E_D) for the edges among the dense ones and (E_{
m cross}) for the dense–sparse edges. Every pair of dense lows shares at least (2cdot16-22=10) highs, so it has at most one common low neighbor if nonadjacent and none if adjacent. Thus the sum over the u sparse sites of (inom{d_D}{2}), where (d_D) is the number of its dense neighbors, is at most (inom{t}{2}-E_D). The elementary inequality (inom{d_D}{2}≥d_D-1) then gives (E_{
m cross}+E_D≤u+inom{t}{2}). Counting sparse edges gives the bound
[
 E_{	ext{low}}le inom u2+u+inom t2.
]
Substituting t=2,3,4 gives total triangle upper bounds (374,374,376), all below 380. For t=5 it gives 380, but excluding the optional size-17 extra contribution gives 379. Therefore every high has at least five dense neighbors, and if no size-17 low exists every high has at least six.

If a size-17 dense low exists, its missed five sites are disjoint from the missed six sites of every other dense low: their two neighbor sets have union at least (17+16-11=22). The other missed sets lie on the remaining 17 sites and have pairwise intersection at most one because the associated dense lows share at most eleven highs. Four such 6-sets would give 24 incidences on 17 sites, forcing at least seven pair intersections by balancing, more than the six allowed. Thus there are at most four dense lows in total, fewer than the five needed at each high.

If no size-17 low exists, at least (22cdot6=132) dense incidences imply at least nine dense lows of size sixteen. Already eight of their missed 6-sets would have 48 incidences on 22 sites, forcing at least thirty pair intersections by balancing, more than the 28 allowed. This is impossible. Thus size 22 is excluded as well.

The new maximum order for these ordinary star high components is 20. This does not exclude the entire order-324 spectral row.
