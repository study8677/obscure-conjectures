# Rank 12 in degree 32/33: the 38-edge case is impossible

Use the [half-neighbor matching bound](../2026-12-07-order-325-rank12-half-neighbor-matching/PROOF.md) and its notation: a half-integral low (w) has four negative sites (J), eight positive sites (I), (e) positive base edges and (q) cross edges. Let (l) be the number of negative degree-one sites, (d) the number of doubled positive-pair slots, and (f) the number of positive sites with no cross edge. We have (d+lge4), (dle3), and (m=e+qle38) even. We rule out (m=38).

With (f) fully missing cross columns and (d) missing positive edges entirely in those columns, at most (28-e-d) missing positive edges can have a site outside those columns. Hence the sum of degrees inside (I) at the other (8-f) sites is at least (7(8-f)-2(28-e-d)). All cross edges are incident to those (8-f) sites. The odd base degree bound of nine gives
[
qle 2(8-f)+2(28-e-d).
]
If (lge3), the earlier bound was already at most 34. If (l=2), the earlier inequalities force (q=12,e=26) at order 38, with (dge2,fge3), and the new bound would give (qle10). If (l=1), then (d=3,fge3,qle16); the new bound gives (qle60-2e), so (e+q=38) forces (e=22,q=16).

Equality in the missing-cross budget now forces (f=3): outside the three fully missing columns the other three negative sites meet every column, and the degree-one negative site meets exactly one of the five remaining sites. Denote that positive site by (u); its cross degree is four, and the other four positive sites outside the three fully missing columns have cross degree three. The three doubled slots are the triangle on the fully missing columns, accounting for three of the six missing positive edges. To keep degrees at most nine, (u) must miss at least two positive edges and the other four sites with cross degree three at least one each. The remaining three missing positive edges have exactly six endpoints. Thus they lie entirely among these five sites and have degree sequence (2,1,1,1,1), with degree two at (u). They form a path of length two centered at (u) plus a disjoint edge. The internal positive base degrees are five at (u) and at each of the three fully missing columns, and six at the other four sites.

There are (32-e=10) low neighbors of (w). The six slots and one leaf can supply at most (6+3+1=10), so all contributions are saturated. There are six half-integral lows from the three doubled slots, three lows from the other three slots, and one signed integral low from the negative leaf. The other three slots are integral: their positive endpoints have at most one missing cross edge, insufficient for a half type. Count triangles through (w):
- Two high neighbors give (4inom52+4inom62=100).
- One high neighbor gives (6(22-5-5)=72) contributions from the six half-integral lows, since their two extra negative sites remove disjoint incident-edge lists of length five from the positive base. The three positive integral supports contribute (11+11+12=34); the signed leaf low contributes five from the positive site (u). Thus there are 111 mixed triangles.
- Two low neighbors give at most (inom{10}{2}-3=42). The signed leaf low pairs to zero with one of each doubled half pair. Indeed its positive mark is at (u), which is never one of a doubled pair's negative positive-site marks, and the leaf coordinate is positive in exactly one of the two half lows (the two (J)-pairs are complementary). In that half low the two marked terms cancel. Half lows have no residual.

The sum is at most (253), whereas the spectral triangle identity requires ((488+22)/2=255). Thus (m
e38), leaving a component cap of 36.
