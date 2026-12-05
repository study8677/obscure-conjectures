# Stronger nonbipartite base bounds for the last order-192 spectra

This strengthens the [ordinary line-graph reduction](../2026-12-05-order-192-ordinary-line-bounds).
Both degree-21/22 candidates have nonbipartite base degrees in 3–11
and at least six low neighbors per high vertex in those components.
In degree 29/30, a high vertex in a nonbipartite base needs at least
14 low neighbors, except possibly an edge between two universal
vertices of an 11-vertex base (12 low neighbors). No complete
spectrum is excluded here. Run `python3 scripts/replay.py` to
rebuild the [finite bounds](certificates/degree-tables.json).

## Degree 21/22, nonbipartite bases of order at least 13

As in the preceding reduction, each low projection is integral,
has squared norm at most three, and base degrees are at most 12
(the low coordinates at any vertex of degree at least four
are nonnegative, while the total row coordinate sum is 12).
If a base vertex had degree one, its edge would have degree sum
at most 13, but every edge has degree sum 24−l≥14. If a degree-two
base vertex has a negative low coordinate, the projection has
two positive neighbor coordinates and no others. Both of those
neighbors must have degree 12 by the edge-degree-sum bound,
and they cannot be adjacent to one another because their
coordinates sum to two. Their two stars then give the low
vertex at least 2(12−1)=22 high neighbors, excluding the
two canceled edges to the negative vertex. This is impossible at
degree 21. At every degree at least three a negative coordinate
would require at least four nonzero integer coordinates.
Thus each low projection on this base is a 0/1 vector with at
most three selected positions, an independent set.

At a high edge of endpoint degrees a,b, exactly 12−a low
neighbors select the a endpoint and 12−b select the other.
Each such low neighbor contributes at most a−1+2 or b−1+2
mixed triangles respectively: after the selected endpoint's
star, at most two other nonzero coordinates can add adjacency
through the other endpoint. The high-only and low-low bounds
are the two star binomials plus min(a,b)−1, and C(l,2), respectively.
The table at triangle count 138−l/2 leaves l in 6,8,10 and
endpoint degrees from 3 to 11.

## Degree 21/22, small nonbipartite bases

Already l≥4. To have l=4 requires a+b=20 and base order 11 or
12, and at most 81 high-only triangles in either case.
An integral low neighbor contributes at most 12 mixed triangles,
as both endpoints have degree at least nine. A strictly
half-integral projection has all entries ±1/2. Let P be its
number of positive entries. The projected center has constant
coordinates 1/2 and squared norm n/4. Cauchy–Schwarz for the
residual against w gives (2P−n−4)²≤(32−n)(12−n), so P≤8
at order 12 and P≤9 at order 11. Both endpoints are
positive for a low neighbor of their edge, giving mixed count
at most 2(P−2).

At order 11 the endpoints are both universal. If P=9,
the two negative vertices are nonadjacent, so every universal
vertex is positive. If there are at least three universals,
their edges within the nine positive vertices already give
at least C(3,2)+3·6=21 high neighbors to the low row. But a
degree-21 vertex has at most 20 high neighbors, since its
number of low neighbors is odd by the diagonal cubic.
If there are precisely two universal vertices, every other
vertex has even degree at least six: the degrees are all even
by the even degree sum on each edge of the connected base;
degree four would need four degree-ten neighbors, but there
are only two. After removing the two negative vertices and
the two universals, the other seven positive vertices support
at least seven edges (each had degree at least six).
The two universal stars in the positive set add 15 further
edges, again beyond 20. Thus P≤8 in either case, and
81+4·12+C(4,2)<136 rules out l=4.
The size bound and a+b≥14 ensure degrees are at least three
and at most 11 for all these small bases. The bipartite
table also lowers the overall maximum base degree to 14.

## Degree 29/30, nonbipartite bases

At base order at least 13 all low projections are integral
(their squared norm is at most three), and degrees are at most
16 by the same coordinate-sum argument, now using sum 16.
If l≤12, then a+b=32−l≥20 implies a,b≥4, so both endpoints
receive only 0/1 coordinates. The same mixed bound with 16−a,
16−b instead of 12−a, 12−b, together with the high-only and
low-low terms, gives fewer than 302−l/2 triangles for every
even l≤12, as the table verifies.

At base order at most 12, l can only be 10 or 12 in the
range at issue. At order 12 and l=10 the edge is between
universal vertices; the high-only count is at most 100.
For l=12 the high-only count is at most 81. A half-integral
projection at order 12 uses its entire norm budget three,
so its inner product with w forces exactly eight positive
coordinates and at most 12 mixed triangles for a low neighbor;
an integral projection also contributes at most 12.
The totals 100+10·12+C(10,2)<297 and 81+12·12+C(12,2)<296
exclude both at order 12. The only smaller base compatible
with a+b≥20 is order 11 and a=b=10 (both universal), l=12.
