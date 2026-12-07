# Bounding rank and owner count for petal components in the 42/43 row

The [earlier petal bound](../2026-12-07-order-324-42-43-petal-rank-bound/PROOF.md) gives at least 44 half-integral low projections to any component with a petal, and component rank at most 10. Half-integral means every coordinate in the signed-incidence model is an integer plus one half. For rank r≥5, all such coordinates are exactly ±1/2: the squared norm is at most 3 and increasing one absolute value from 1/2 to 3/2 gives at least `r/4+2>3`.

Each petal owner coordinate is +1/2, since twice that coordinate is the sum of the two petal-member adjacency bits. Deleting b selected owner coordinates leaves sign words of length r−b with all distances unchanged. For two such lows at word distance d the projected inner product is `(r−2d)/4` and each residual vector has squared norm `(12−r)/4`. The complete inner product g between distinct low vertices is 0 or 1, so their normalized residual inner product is `s=(4g−r+2d)/(12−r)∈[−1,1]`. The finite checks include every distance and both g values satisfying this bound.

## Rank ten: an extra binary coordinate

For r=10, delete one owner. The formula requires the nine-bit distance to lie from 2 through 6. At d=2, g must be 1 and the normalized residual inner product is −1, so the residuals are opposite. Choose a linear functional not vanishing on any residual vector (avoid finitely many proper hyperplanes) and append its sign. Every distance-two pair increases to distance three; all other distances were already at least three and increase by at most one. The ten-bit code has distances from 3 through 7.

Let K_j(d) be the Krawtchouk coefficient `Σ_k (−1)^k binom(d,k)binom(n−d,j−k)` for words of length n. The nonnegative sum of character squares for each j gives a nonnegative sum of K_j over all ordered pairs. For n=10 the combination K₂+K₈+3K₁₀ evaluates to 93 on the diagonal and −3 at each allowed distinct distance. For code size M, `0≤93M−3M(M−1)`, giving M≤32, a contradiction.

## Rank nine and two owners: vector-valued character sums

For sign strings x,y at distance d, the sum of products of their j-coordinate characters is K_j(d). Both K_j(d) and K_j(d)s have nonnegative sums over all ordered pairs: for the latter, the sum equals `Σ_{J:|J|=j} ||Σ_x χ_J(x) u_x||²`, where u_x is the normalized residual vector of the corresponding low vertex. These sums run over low vertices, so identical projected words are permitted.

For rank nine and one fixed owner, use the positive combination
`4K₂+K₃+K₈+s(12K₁+3K₂+3K₇+12K₈)`.
It is 385 on the diagonal and −15 on every allowed distinct pair, giving M≤26. Hence r≤8.

If there are two distinct owners, they lie on the same side of a bipartite base by the [common projection argument](../2026-12-07-order-324-42-43-petal-rank-bound/PROOF.md). Connectedness then requires at least three base vertices, and there are at least two petals, so 5≤r≤8. Remove two fixed owner coordinates and use these kernels:

| r | kernel | diagonal | distinct pair upper bound |
|---|---|---:|---:|
| 5 | K₂ + 7s(K₁+K₃) | 31 | −1 |
| 6 | K₂+K₄ + 3s(K₁+K₃) | 31 | −1 |
| 7 | 5K₂+K₄ + 20sK₁ | 155 | −5 |
| 8 | 14K₂+K₄ + 40sK₁ | 465 | −15 |

The diagonal is 31 times the magnitude of the negative bound in each row. Thus there can be at most 32 lows, not 44. All petals in a component have the same owner.
