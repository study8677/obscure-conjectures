# Parity and degree caps in the two order-325 spectral rows

We consider the two order-325 rows of the [five-row local bounds](../2026-12-07-five-spectral-rows-high-minimum-degree/PROOF.md): degrees 32/33 with Laplacian roots 5,26,35, and degrees 36/37 with roots 5,30,39. The Gram matrix is (Q=MI-L), for (M=35,39) respectively. Low vectors have squared norm three, highs have squared norm two. The positive frame eigenvalues have minimum nine, and the total projection cost is (325/M). Use the [ordinary site-pair intersection bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md): when either effective site degree is at least ten, their common count is at most one.

## Every vertex has an even number of high neighbors

Apply the cubic identity underlying the [induced-degree bounds](../2026-12-07-five-spectral-rows-high-minimum-degree/PROOF.md) at both degrees. If a vertex has h high neighbors and T triangles then:
- in 32/33, (2T=488+h) at a low and (678+h) at a high;
- in 36/37, (2T=684+h) at a low and (902+h) at a high.

All four constants are even, so h is even at every vertex, and the same earlier bound gives (h≥6) at highs. In an ordinary line-graph base this means the sum of the endpoint degrees of each base edge is even. By base connectivity all sites have the same degree parity. In a petal base, replace owner degree by ordinary degree plus twice the number of petals at that owner. A petal high has induced degree two less than this augmented degree; hence every owner has even degree, and along ordinary edges the endpoint augmented degrees have the same parity. Connectivity then makes all ordinary base degrees even. In particular both sides have at least two sites (if one side had size one then every opposite site had degree one). The [twin and rank argument](../2026-12-07-order-324-41-43-large-bipartite-base/PROOF.md) still gives a strictly half-integral low projection in every petal component, now forcing rank (r≤12) because the low norm squared is three. For owner-side size (a≥2), opposite-side size b and k petals, its order divided by cost is at most ((ab+2k)/a≤b+k=r-a≤10).

## Even ordinary bipartite bases

For a site of degree (s≥10), the common-neighbor bound implies that two-step paths from it have distinct endpoints other than itself. Every neighbor of an all-even base has degree at least two; consequently its side contains at least (s+1) sites, and the opposite side at least s. Its projection cost is at least (s(s+1)/(2s+1)). By monotonicity, degree 20 or higher in 32/33, or degree 18 or higher in 36/37, exceeds the respective total budget. Thus the even-base site caps are 18 and 16.

## Odd ordinary bipartite bases and their private highs

At a site of odd degree s, its s incident edges form a clique of graph highs. A *private* high is one whose opposite base site has degree one, hence its other high neighbors are exactly the other (s-1) clique vertices. A low with b neighbors in this clique has squared projection (b-b^2/(s+1)≤3). For (s≥17) this gives (b≤3) or (b≥s-2). Call these sparse and dense respectively.

From (Q^2-9Q), the low-pair common-neighbor limits are 14 when nonadjacent and 17 when adjacent in the 32/33 row, and 18 and 21 in the 36/37 row. For a high–low pair the limits are 16 and 20, respectively, in 32/33, and 20 and 24 in 36/37. These follow from the same two-coordinate PSD bound (the high and low diagonals are 19,14 or 23,18, respectively). Therefore a nonuniversal dense low cannot occur when (s-2) is larger than the nonadjacent high–low bound. A universal dense low can occur only if (s-1) is at most the adjacent bound, and at most one is possible when s exceeds the adjacent low-pair bound.

At a private high there are (s-1) high neighbors and (H-s+1) low neighbors, where H is its full high degree (33 or 37). For (s≥19) in 32/33 or (s≥23) in 36/37, the only dense candidate is universal, present at most once; for (s≥23) in 32/33 or (s≥27) in 36/37 it cannot occur at all. The exact check bounds triangles at the private high by
[
 inom{s-1}2+2(H-s+1)+inom{H-s+1}{2}+
 egin{cases}
 s-3 & 	ext{if a universal low is allowed},\
 0 & 	ext{otherwise}.
 end{cases}
]
For every such odd s up to the [clique cap](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md) (H-7), this is below its required triangle count. Therefore these sites cannot have any private neighbor.

### One further odd degree excluded in each row

Take (s=17) in 32/33 or (s=21) in 36/37. The dense count (b=s-2) is impossible by the parity of the low's full number of high neighbors, as follows. Project such a low w onto the whole clique span. Its squared residual off that span is (9/(s+1)≤1/2). Every high outside the clique is either orthogonal to its span or is adjacent to exactly one clique high, since the base is ordinary bipartite. For an outside high g sharing that single edge, its projected dot with w is (arepsilon-(s-2)/(s+1)), where (arepsilon) is the corresponding adjacency bit from w to the shared clique high. The squared norm of g's residual is (1+1/(s+1)), by the inverse clique Gram matrix. Thus the residual dot has magnitude at most (3sqrt{s+2}/(s+1)), strictly less than ((s-2)/(s+1)) in the two cases. If (arepsilon=0) the full dot would be negative; if (arepsilon=1) the full dot cannot be one. So every connector has (arepsilon=1) and no connector is adjacent to w.

A clique-orthogonal outside high cannot be adjacent to w if (s=21), by the strict residual norm bound (9/(s+1)<1/2). For (s=17), equality in Cauchy–Schwarz would require w's residual to equal half that outside high vector g. The high g has a high neighbor (g'), by the minimum high-induced degree six; this neighbor is outside the clique because g is clique-orthogonal. The full dot of w with (g') would then be (1/2) if (g') is clique-orthogonal and (1/2+3/(s+1)) if it is a connector with its forced bit (arepsilon=1). Neither value is an adjacency bit. Thus w has no outside high neighbors in either case, impossible for the odd count (s-2).

The dense lows consequently have b≥s−1. Any pair shares at least (s-2) highs, more than the nonadjacent low-pair allowance, so the dense group is a clique in the graph. Such a pair shares every other dense low as a neighbor as well, so there can be at most four dense lows (in 32/33, (15+(#-2)≤17); in 36/37, (19+(#-2)≤21)). Using at most four dense contributions of (s-1) instead of two in the preceding private-high triangle bound again contradicts the required triangle count in both cases. Thus s=17 in 32/33 and s=21 in 36/37 cannot have any private neighbor either.

In an all-odd base, a site with no private neighbors has all neighbors of degree at least three. Counting distinct two-step endpoints at any such degree (s≥10) gives (a≥1+2s), (b≥s); its cost is at least (s(1+2s)/(1+3s)). This is above budget for (s≥17) in the first row and (s≥21) in the second. Thus the odd ordinary bipartite site caps are 15 and 19, respectively. These bounds do not exclude either full spectral row.
