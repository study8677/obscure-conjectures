# Excluding a ten-vertex smaller base side

Use the order-324 42/43 rank-five row with roots 9, 32 and 45. For a vertex of degree d, let k be its number of degree-43 neighbors. The diagonal of the cubic Laplacian identity gives
`(L³)xx=86(d²+d)−2133d+12960−40`.
Direct expansion gives `d³+2d²+42d+k−2e(N(x))`, where e(N(x)) counts edges among the neighbors. Comparing modulo two shows k is even at every vertex. Thus the high-induced degrees are even. In any ordinary line component, a high vertex represents an ordinary edge uv with induced degree `d_B(u)+d_B(v)−2`; its evenness forces equal parity of the two base degrees. Hence the connected base B has the same degree parity everywhere.

Take t=10 for the smaller side of the [large ordinary bipartite base](../2026-12-07-order-324-42-43-host-side-ten/PROOF.md), s for its other side and N for its edges. At most six vertices in the t-side have degree above 13, since a space supported on seven such vertices contradicts the at-most-six positive modes of the signless Laplacian minus 13I. Thus N is bounded by six times the largest allowed parity degree no greater than s, plus four times the largest allowed parity degree no greater than 13. Also N has the degree parity times each side size modulo two. Combining those bounds with the projection inequality in the linked proof leaves only:
- s=24: either parity, N=186 or 188;
- s=25: even degrees, N=188.

At either base size the principal cost st/(s+t) is above 6.7, while the total cost budget is 7.2. Any nonempty other component would contribute at least 1/2: for order j and maximum degree at most j−1, the Gram-sum Cauchy bound gives cost at least j/(j+1)≥1/2. So H is entirely the ordinary line graph of B and N=188.

## No odd degrees when s=24

With odd degrees, the t-side degrees at most 13 are at most 13 and the others at most 23. At least six must exceed 13, because otherwise N≤5·23+5·13=180. Eliminate those six positive coordinates from the signless Laplacian minus 13I. Its Schur complement must be negative semidefinite: congruence preserves the counts of signs and there are no positive modes left. A remaining vertex on the t-side cannot have degree exactly 13. Its Schur diagonal would be zero (it is orthogonal to the six selected coordinates from its own side) and it has an unchanged nonzero entry to a neighbor. A symmetric negative semidefinite matrix cannot have a zero diagonal and a nonzero entry in that row, as its quadratic form on the two coordinates would take both signs. Hence all four remaining degrees are at most 11, giving N≤6·23+4·11=182, a contradiction.

## Even degrees

For s=24 or 25 the six selected degrees are at most 24 (the largest even number possible). There must be exactly six above 13 since `5·24+5·12=180<188`. Put m for their total shortfall from 144. The other four degrees are even and at most 12; their sum is `188−(144−m)=44+m`. Hence m∈{0,2,4}.

For m=4 all four remaining degrees are 12. In the Schur complement use the vector one on the four remaining t-side vertices and the vector one on the entire s-side. Their diagonal entries are −4 and −B, with cross entry 48, where
`B=13s−188+Σ_j d_j²/(d_j−13)`
and the six d_j are in {20,22,24}. This follows from subtracting the outer product of each eliminated hub's neighboring indicator divided by its positive diagonal d_j−13. Thus `B≤325−188+6·400/7<576`. Negative semidefiniteness would require `B≥48²/4=576`, a contradiction. This excludes m=4 at both base sizes.

Now m=0 or 2. Choose one of the four remaining t-side vertices of degree 12, which exists because their total is at least 44 and their even degrees are at most 12. Let c_j count how many of these 12 neighbors are not adjacent to selected hub j. In the Schur complement, use the coordinate of the chosen vertex and the indicator of its 12 neighbors. The diagonal and cross entries are −1, −B and 12. Negative semidefiniteness would require B≥144.

The total degree over those 12 neighbors is at least `96−2Σ c_j`. Indeed, a neighbor missing k of the six hubs has degree at least 7−k (six hubs less the missing ones, plus the chosen vertex). Its degree is even, so it is at least `8−2k`. The dot product of the neighbor indicator with the j-th hub's adjacency indicator equals 12−c_j. It follows that
`B≤60+Σ_j [2 c_j+(12−c_j)²/(d_j−13)]`.

All six selected hubs have degree 24 unless exactly one has degree 22 (when m=2). A degree-24 hub misses at most one edge in either s=24 or s=25, hence c_j∈{0,1}. Its term is at most 144/11. A degree-22 hub misses at most three edges, hence c_j∈{0,1,2,3}; its term is at most 16. Consequently B is at most the larger of `60+6·144/11` and `60+5·144/11+16`, both strictly below 144. This excludes both even base sizes and completes the contradiction for t=10.
