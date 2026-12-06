# A cubic identity excludes the whole minus-six and minus-five basis slices

Consider the connected order-320 spectrum with degrees 36/37 and distinct positive Laplacian roots 2, 32, 40. Let A be its adjacency matrix, D its diagonal degree matrix and L=D−A. The Laplacian has zero eigenspace spanned by the all-ones vector. Applying the polynomial with these three positive roots to L therefore gives
[
L^3-74 L^2+1424L-2560I=-8J.
]

For distinct degree-37 vertices u and v, write e=A_uv, c=(A²)_uv, and let C be their common-neighbor set. The off-diagonal expansion gives
[
(L^2)_{uv}=c-74e,qquad
(L^3)_{uv}=-3cdot37^2e+74c+sum_{win C}d_w-(A^3)_{uv}.
]
Inserting these values in the cubic identity yields
[
(A^3)_{uv}=sum_{win C}d_w-55e+8.
]
If u and v are adjacent, the walks u→x→u→v for x a neighbor of u, and u→v→y→v for y a neighbor of v, are distinct except for u→v→u→v counted in both classes. Thus (A³)_uv≥37+37−1=73, and the common-neighbor degree sum is at least 120. Since every degree is at most 37, c≥4. A nonadjacent pair has c≥0 without this argument.

The [rank-five projector Gram](../2026-12-06-order-320-36-37-a2-minus6-prefix8102/PROOF.md) is P=(L−32I)(L−40I)−4J. For the same pair, P_uv=c−2e−4. Consequently P_uv≥−2 when adjacent and P_uv≥−4 otherwise. The same inequality extends to all three degree types. For endpoint degrees x,y, put K=74(x+y)−(x²+xy+y²)−1424. The expansion gives (A³)_uv=K e+(x+y−74)c+∑_{w∈C}d_w+8. For an edge, this is bounded below by x+y−1 (the same walk count) and above by K+(x+y−37)c+8, using d_w≤37. This forces c≥2 for degree pair (36,36), ≥3 for (36,37), and ≥4 for (37,37). Substitution in P_uv=c+(72−x−y)e−4 yields P_uv≥−2 for every adjacent pair. The lower bound −4 for nonedges is uniform too.

In particular no all-high basis can contain −6 or −5, irrespective of determinant, coordinates, or the rest of the Gram matrix. This supersedes the finite prefix exclusions for the minus-six slice and leaves the possible canonical first entries −4 through 8 after the [upper-tail exclusion](../2026-12-06-order-320-36-37-a2-upper-tail-9/PROOF.md). The full spectrum is still open.
