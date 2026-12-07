# A fractional trace bound at order 25 in minimum-cost E8

Use the [E8 root section and switching setup](../2026-12-07-order-325-minimum-e8-high-orders/PROOF.md), the [minimum high degree six](../2026-12-07-five-spectral-rows-high-minimum-degree/PROOF.md), and the [fractional frame trace](../2026-12-07-order-325-balanced-trace-budget/PROOF.md). Let \(U\) be the rank-eight span of a high component with 25 highs and squared common projection cost two. Its root section uses 25 of 28 complementary pairs of roots in the standard coordinates with \(P_U=(1,1,0,\ldots,0)\).

## Exact orbit and projection types

For each triple of omitted pairs, fix one representative of each remaining pair. With 25 sites, the all-even orientation is unique up to simultaneous reversal: switch exactly the initial odd-degree sites, or the complementary set of those sites. This follows from the switching-parity identity already used at order 27. The two orientations are isometric by reflection across the line of \(P_U\) within the section. The exact script checks all omitted triples and finds 2016 whose even orientation has minimum degree at least six. All 2016 form one orbit under reflections in the E8 roots perpendicular to \(P_U\): the script generates the permutations of the 28 pairs given by those reflections, then verifies that the orbit of one allowable omitted triple is exactly the allowable list. The isometries fix \(P_U\) and preserve all adjacency bits, so uniqueness of the even orientation makes it sufficient to check one representative.

For that representative choose eight independent selected roots and enumerate all \(2^8\) bit evaluations of a low on them. Each yields a unique candidate projection \(y\) by exact rational inversion. Keep only candidates with \(\|y\|^2\le3\) that pair to bits with all 25 roots. In each row additionally apply Cauchy–Schwarz to the residual dot \(1-y\cdot P_U\) against the part of \(P\) outside \(U\). If the component high count of the low is odd and its residual norm squared at most \(3/4\), drop the candidate by the [short residual lemma](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md) and even high-neighbor parity. The resulting possible \((s,q)=(y\cdot P_U,\|y\|^2)\) types, the same in both rows, are:
\[
(0,0),\ (1/2,1),\ (1/2,2),\ (1,2),\ (3/2,2),\ (2,2).
\]
There are eight projections of type \((3/2,2)\), and one of type \((2,2)\). These types have at most one low per projection: two equal norm-two projections force opposite unit residuals, but both residuals would have the same nonzero dot \(1-s\) with the outside part of \(P\).

## Compressed trace

Each low satisfies \(q\ge 2s\), except that the eight projections of type \((3/2,2)\) may reduce this by one per projection and the one of type \((2,2)\) by two. The whole vertex sum is \(M P\), and the 25 highs each pair to one with \(P_U\). Thus \(\sum_{\rm lows}s=2M-25\), giving
\[
\operatorname{tr}(\Pi_U F)=50+\sum_{\rm lows}q
\ \ge\ 50+2(2M-25)-10=4M-10.
\]
By the spectral trace identity the left side is \(72+(M-14)t_U+(M-9)2M/325\), where \(t_U=\operatorname{tr}(\Pi_U\Pi_S)\) is the fractional middle resource. For \(M=35,39\) this gives respectively \(t_U\ge262/105,334/125\). Such costs sum over orthogonal components subject to the total multiplicities seven and six, respectively. This bound does not exclude either spectral row by itself.
