# The size-eight profiles in the order-324 degree-40/43 row are impossible

Use the [side bound](../2026-12-07-order-324-40-43-host-side-eight/PROOF.md), which gives smaller side t≤8 and base degree at most 36 for every large ordinary bipartite high-component base. Assume t=8 and let the larger side have size s, so v=s+8. Its normalized projection cost is C=8s/v≤36/5; let D=36/5−C. There are 230 highs and 94 lows, the positive frame has rank 81, and the total trace is 930.

If the host has zero modes above nine, its edge count N≤9C and the outside order 230−N costs at least (230−N)/45. This would force total cost at least 230/45+(4/5)C>36/5, since v≥35 and C≥216/35. Thus the number p of host modes above nine lies in [1,6]. Use the two component degree caps from the linked side bound, connectivity N≥v−1, and the outside lower costs (230−N)/45 or (230−N)/9 if p=6, in either case also at least 1/2 when nonempty. The exact checks give 76 profiles and for each 35≤s≤72 and N>2s+6.

## Sparse gauges and safe sites

For v≥43, every low has at most five marks: the earlier bound of six and the modal-pair identity exclude six because 6(v−6)>5v. All nonzero marks have magnitude one. If there are three through five marks and one magnitude at least two, its modal-pair contribution alone, together with those of the other marks, gives at least (m+3)(v−m)>5v, impossible. If there is just one mark, connectivity gives the marked site an unmarked neighbor, so their edge bit gives magnitude at most one. If there are two marks, a magnitude at least three or both magnitudes at least two would again exceed the modal-pair budget. The only possibility with magnitude two would be one such site and one magnitude-one site. The magnitude-two site cannot have an unmarked neighbor, so is adjacent to the other marked site only. The adjacency bit forces their unsigned incidence marks to be +2 and −1, respectively. But the negative site cannot have an unmarked neighbor either, so both would have degree one, contrary to host connectivity on v≥43.

For one low let A and B' denote its signed sums on the larger and smaller sides, and let m≤5 be its number of marks. Set S=A−B'. Its projection squared norm is m−S²/v and its projected dot with P is (8A+sB')/v. Cauchy–Schwarz on its residual part implies
`[1−(8A+sB')/v]²≤D[5−m+S²/v]`.

On the larger side, N>2s+6 guarantees at least two sites of degree at least three. If such a site were negatively marked, the low would need at least three positive opposite marks. A spare negative opposite mark is impossible without a positive larger-side mark, and only one spare mark is available. Thus (A,B',m) must be one of (−1,3,4), (−1,4,5), (−2,3,5), (0,3,5). All violate the low-dot bound for 35≤s≤72. Hence the two sites are safe from negatives and a contrast on them forces the larger-side weighted degree k≥9, as in the [frame trace argument](../2026-12-07-order-324-41-43-host-side-eight/PROOF.md).

## The remaining three ranges

The total signed mark count is (s−8)k+360−2N≥9s+288−2N. If E is the trace of all low projections to the incidence span, then E≥(1−5/v) times this signed lower bound since S²≤5m. The full frame satisfies F≥9I+36proj_P, because P is its 45 direction and the positive ambient space has least eigenvalue nine. On the incidence complement, of dimension 82−v, the frame trace is at least 9(82−v)+5D. Subtracting this and the host high contribution 2N from 930 gives E≤192−2N+9v−5D.

- For s≤53 the lower bound already exceeds the upper bound in every retained profile.
- For 54≤s≤56 a low with m=5 and |S|=5 violates the low-dot inequality for every possible signed side sum. This is a finite test of the two sets of six possibilities (A,B')=(i,i−5) and (−i,5−i), with 0≤i≤5. Thus S²≤4m for every low, since the other five-mark cases have smaller |S| and all m≤4 satisfy this bound. This improves the projection trace lower factor to 1−4/v, which exceeds the upper bound in each retained profile of this range.
- For s≥57, a low with A≥4 must have one of (A,B',m)=(4,0,4),(4,1,5),(4,−1,5),(5,0,5), each excluded by the low-dot inequality. Thus A≤3 for all 94 lows. Their signed larger-side mark count is at most 282, but sk−N≥9s−N>282 in every retained profile.

All 76 profiles are now excluded. Thus t≤7 for every large ordinary bipartite base in the row.
