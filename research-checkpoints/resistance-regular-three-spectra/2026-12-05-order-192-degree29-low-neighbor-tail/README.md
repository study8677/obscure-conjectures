# Degree 29/30: remove the last nonbipartite low-neighbor exception

This strengthens the [nonbipartite-base bounds](../2026-12-05-order-192-nonbipartite-bounds).
In the order-192 degree-29/30 candidate, a high vertex in any
nonbipartite base has at least 14 low neighbors, and if the base
has at least 13 vertices then it has at least 16. There is no
longer an exceptional edge at l=12. This does not exclude the
spectrum or all nonbipartite components. Run `python3 scripts/replay.py`
for the exact [dot and triangle table](certificates/cap.json).

The only remaining l≤12 case had base order 11 and both endpoints
universal, corresponding to l=12 and a required 296 triangles
through the high vertex. At most 81 are high-only, at most C(12,2)=66
are low-low. Each integral low projection has squared norm at most
three; it selects one of the two endpoints and possibly two other
base vertices. This gives at most 9+2=11 mixed triangles.

A strictly half-integral projection has all coordinates ±1/2
and leaves squared norm 1/4 in the orthogonal residual. If P is
its number of positive coordinates, its residual pairs with the
residual w by 1−(2P−11)/4=(15−2P)/4. Here w has squared norm 6
and projection onto this component has squared norm 11/4.
Consequently (15−2P)²≤13 and P≤9. If all half-integral low
neighbors have P≤8, each contributes at most 2(8−2)=12
mixed triangles, and the total is at most 81+144+66=291.

Suppose a P=9 row occurs among the low neighbors. Any other
half-integral low projection on this 11-vertex base has a
projected inner product with it equal to an odd integer divided
by four. The full inner product of distinct rows is 0 or 1,
while their residual inner product has absolute value at most
1/4. The only possible residual inner products are therefore
exactly ±1/4, forcing the residuals to be equal or antipodal.
That leaves `|(15−2P)/4|=3/4`, so P is 6 or 9 for every
half-integral low neighbor. Two P=9 rows must have disjoint
negative pairs: if the negative pairs intersect, the projected
inner product is at least 7/4, and adding a residual of magnitude
at most 1/4 cannot give a full inner product at most one.
Both endpoints of the high edge must be positive for any
low neighbor, so those disjoint pairs occupy only nine places,
and at most four P=9 low neighbors are possible. They contribute
at most 14 mixed triangles each. The other low neighbors contribute
at most 11 (integral) or 8 (P=6). Again the total is bounded by
81+4·14+8·11+66=291<296.

## Larger nonbipartite bases: l=14 is impossible too

At base order at least 13 all low projections are integral, with
squared norm at most 3, and base degrees are at most 16. If l=14,
the endpoint degrees satisfy a+b=18. A projection coordinate at
a vertex of degree at least three is nonnegative (a negative
coordinate would require at least four nonzero positions).
If the smaller degree is two, the other degree is 16, with all
low coordinates at that endpoint zero by the degree-sum identity.
Every projection coordinate at the degree-two endpoint is then
nonnegative as well, being the edge pairing itself. Thus each
low neighbor selects exactly one endpoint, and the numbers selecting
the degree-a and degree-b endpoints are 16−a and 16−b.

Let g count common base neighbors of the endpoints. For a low
neighbor selecting the degree-a endpoint, the further positive
coordinates making mixed triangles through the degree-b endpoint
must avoid those g common neighbors; otherwise a base edge would
have both coordinates positive. There are at most
min(2,b−1−g) such further coordinates. Interchanging the endpoints
gives the analogous bound. The exact table maximizes
the two high-only star binomials plus g, these mixed bounds,
and C(14,2). The maximum is 293, less than the required 295.
