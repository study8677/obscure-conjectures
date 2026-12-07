# The degree-30/34 row bounds the smaller side by ten

Use the [large-base reduction](../2026-12-07-order-324-30-34-large-nonstar-base/PROOF.md), with 273 highs of squared Gram norm two and 51 lows of squared norm six. The positive frame has rank 75 and eigenvalues 36,34,9, with at most seven high-block modes above nine. The normalized projection cost budget is nine. Consider any large ordinary bipartite high-component base with sides s≥t, order v=s+t≥36, N edges and p modes above nine. Its cost is C=st/v; write D=9−C.

## Outer profile screen

Suppose t≥11. We have t≤18 by C≥t/2 and C≤9. If p=0, N≤9C and the outside components cost at least (273−N)/36 by the Gram-sum bound on maximum induced degree 34. This would give total cost at least 273/36+(3/4)C>9. Thus 1≤p≤7. The same outside bound applies in general, improved to (273−N)/9 when p=7, and every nonempty outside component costs at least 1/2. 

Use both base side degree caps: all degrees are at most 35 (with an adjacent site positive and the corresponding high induced degree at most 34) and at most the opposite side size. Each side has at most p sites of degree above nine, and if there are exactly p then any nonhub has degree at most eight by the [zero Schur-diagonal constraint](../2026-12-07-order-324-41-43-large-nonstar-base/PROOF.md). Take the maximum degree sum over counts of those hubs. Also use the principal-block trace 2N≤9(v−1)+27p and the [complete bipartite missing-edge trace](../2026-12-07-order-324-41-43-host-side-ten/PROOF.md) at cutoff nine. The latter gives at least ((s−1)(t−9)+(t−p)(s−9))/2 missing edges because t>p. Lastly N≥v−1 by connectivity.

The exact table leaves 36 profiles in t∈{11,12} with v≥45. In each it gives N>3(s−1)+t and the numeric inequalities below.

## Safe sites of degree at least four

In any base with v≥36, the modal pair-count argument for squared norm six first bounds the number m of marks by twelve, then bounds it by seven because m(v−m)>6v for m=8,…,12. The integer gauge z has squared coordinate norm W with projected squared norm E_l=W−S²/v≥(1−m/v)W, where S=z·σ and σ is alternating. For each retained profile v≥45 gives floor(6v/(v−7))≤7, hence W≤7.

If a larger-side site of degree at least four were negatively marked by a low, that low would need at least four positive smaller-side marks. Its gauge must then have all entries of magnitude at most one: the five required nonzero entries alone contribute five to W, and any magnitude larger than one adds at least three. Thus at most two spare marks may remain. If there are no negative smaller-side marks then A≥−3 and B'≥4, where A,B' are the signed sums on the larger and smaller sides. If there is such a negative it requires a positive larger-side neighbor, consuming both spare marks, so (A,B')=(0,3). In either case tA+sB'≥u=min(4s−3t,3s). The low projected squared norm is at least m−m²/v≥5−25/v, using m≥5 and v≥45. Its projected dot with P is at least u/v>1, but the required residual correction cannot have magnitude more than sqrt(D(1+25/v)). In every profile the exact table gives (u−v)²>(9v−st)(v+25). This forbids the negative mark. A mark of magnitude two or more at a larger-side site of degree at least four would force at least four opposite nonzero marks, giving W≥8. Thus all marks there are zero or one.

## The trace contradiction

As N>3(s−1)+t, there are at least two larger-side sites of degree at least four. A contrast on them has frame Rayleigh quotient the signed weighted larger-side degree k minus their nonnegative co-mark count, since the gauge offsets cancel. Hence k≥9. Weighted degrees are constant on each side and sum to 36 on a base edge because its full high degree is 34. Therefore the total signed gauge count is (s−t)k+36t−2N≥9s+27t−2N. Each low projection squared norm is at least (1−7/v) times its signed mark sum, since W dominates the signed sum for integer z. Thus the sum E of the low projected squared norms is at least (1−7/v)(9s+27t−2N).

All 273 highs and 51 lows contribute total frame trace 852. The host highs contribute 2N to the incidence span and no other highs contribute there. The complement, of dimension 76−v, has trace at least 9(76−v). Hence E≤168−2N+9v. The exact table gives strictly greater lower than upper bound for every retained profile. This excludes t≥11.
