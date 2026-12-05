## Lower bound on low neighbors in the remaining bipartite bases

Under the [bipartite reduction](DERIVATION.md), consider a high vertex
with l low-degree neighbors, corresponding to a base edge with endpoint
degrees a,b, a+b=32−l. For any two distinct high vertices in the star
of a base vertex of degree a, the B off-diagonal entry is their total
number of common neighbors minus 8: they are adjacent and both have
degree 30. Cauchy–Schwarz bounds the entry by 14. At least a−2 of their
common neighbors are high, so they have at most 24−a common low
neighbors. In particular no star degree exceeds 24.

The high-only triangle count is C(a−1,2)+C(b−1,2): in a bipartite base
a triangle of edges through a fixed edge must lie in one of its two
stars. The mixed triangle count is at most (a−1)min(l,24−a) +
(b−1)min(l,24−b), by applying the pair bound separately to the two
stars. At most C(l,2) triangles have both other vertices low.
The exact table enumerates all upper bounds for 0≤l≤10 and a+b=32−l.
It excludes l≤4, a=1 or b=1, and a≥21 or b≥21. Thus every high vertex
has 5–10 neighbors of degree 28, and every underlying bipartite
base has degrees from 2 to 20. This is a necessary condition.

Replay: `python3 scripts/bipartite-neighbor-bound.py`.
