# Bipartite base projection: an exact edge-capacity screen

The four order-288 spectra left by the preceding checks have [only pure line-graph components](../2026-12-06-order-288-no-attached-components/PROOF.md). Consider one connected bipartite base graph with side sizes u,v and M ordinary edges. Put s=u+v. Its unsigned-edge vectors eᵢ+eⱼ span the orthogonal complement of the vector taking +1 on the first side and −1 on the second. That subspace has dimension s−1. The normalized sum w of all Gram rows, divided by c, has squared norm n/c. Its projection on this component has coordinate v/s on the first side and u/s on the second, since it pairs to one with each edge row and is orthogonal to the null direction. Its squared norm is C=uv/s.

For any low projection x, all pair sums xᵢ+xⱼ along edges are integers. Connectedness implies a common fractional coordinate offset on the first side and its negative on the second. Thus x can be lifted to an integral vector z by adding a multiple t of the null direction, with |t|≤1/2. Let A,B be the integral coordinate sums of z over the two sides. Orthogonality gives t=(A−B)/s. The sum of the coordinates of x on either side is the same value ρ=(vA+uB)/s. The squared norm of x is the squared norm of z minus (A−B)²/s.

For k integers summing to m, the sum of squares is at least f(k,m), obtained by taking as-even-as-possible values (moving a pair of values differing by two or more toward each other lowers the sum of squares). A low has squared norm at most 3. Its lifted sums therefore obey
```
|A| ≤ u/2 + sqrt(3u),  |B| ≤ v/2 + sqrt(3v),  2|A−B| ≤ s,
f(u,A) + f(v,B) − (A−B)²/s ≤ 3.
```
Enumerate those integers with vA+uB>0, taking the minimum ratio κ of the last expression to ρ. This gives ||x||²≥κρ also at nonpositive ρ since κ>0. The bound 0<κ<2 follows directly from the exact finite enumeration; in particular a lift with a single one on the smaller side is eligible and yields a ratio below two.

Each high in the component contributes squared norm two and part sum one, and every other high is orthogonal. The total low part sum is cC−M, because the sum of the full rows is c w. Thus the trace of the Gram operator projected to the component span is at least 2M+κ(cC−M). As in the [nonbipartite trace bound](../2026-12-06-order-288-nonbipartite-center-bound/PROOF.md), its upper bound is
```
(c−b)(s−1) + bcC/n + (b−a) min(r,s−1),
```
where r is the multiplicity of a. Comparing these exact bounds yields a linear upper bound on M.

The ledgers also enforce connectedness (M≥s−1), the global center and rank caps, the simple bipartite edge cap uv, and the global lower bound m on high induced degree. Every edge of base degrees x,y has x+y−2≥m, so side degrees are at least max(1,m+2−u) and max(1,m+2−v), respectively. The summed side bounds give the crude lower edge count before using the trace. This exact trace step rejects 3,318, 2,995, 164 and 1,170 previously unexcluded part-size-and-edge triples in the four rows in the stated order. Nonbipartite components and combinations of the retained bipartite shapes are not excluded by this checkpoint.
