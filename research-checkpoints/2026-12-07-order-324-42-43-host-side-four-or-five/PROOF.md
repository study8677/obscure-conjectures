# Rank-aware budget for the components outside the large base

Use the same order-324 degree-42/43 row, normalized Gram budget 36/5, shifted high rank bound 49, and [unique large ordinary bipartite base](../2026-12-07-order-324-42-43-large-bipartite-base/PROOF.md). Let its side sizes be s≥t, v=s+t≥27, with N edges. By the [six-side exclusion](../2026-12-07-order-324-42-43-host-side-five/PROOF.md), t≤5. The host cost is st/v, its incidence rank is v−1, and all remaining high components together have rank at most 50−v≤23 and contain 188−N high vertices. Their subspaces are orthogonal because distinct high components have Gram product zero. The sum of all costs, squared norms of projections of the same P, is at most 36/5.

## Certified lower cost envelopes

For any high component with m vertices and shifted rank r, its Gram matrix G has diagonal two and off-diagonal zero or one. The entrywise square G◦G equals G+2I and is positive definite, and is also the Gram matrix of the squared tensor vectors in the symmetric square of an r-dimensional space. Consequently m≤r(r+1)/2. In any connected component of order m the highest possible induced degree is e(m)=min(42,2⌊(m−1)/2⌋), since the cubic parity identity makes every high-induced degree even. With an additional upper degree bound e₀ if available, summing the component Gram vectors and using Cauchy–Schwarz on their dot with P yields cost at least m/(2+min(e(m),e₀)). Without e₀ use e(m).

The [component classification and costs](../2026-12-07-order-324-42-43-large-bipartite-base/PROOF.md), with the [petal rank and owner reduction](../2026-12-07-order-324-42-43-petal-rank-eight-one-owner/PROOF.md), give these exhaustive types. The listed parameter intervals are necessary envelopes, not claims that all these components exist.

- Ordinary bipartite line component: base sides a≤b, a+b=r+1, m≥r by connectivity. Base degrees have a common parity p∈{0,1}. A degree upper bound B on a side is replaced by B−((B−p) mod 2); counting the two edge sums gives the minimum of their parity caps, and m≡ap≡bp mod 2. Cost ab/(a+b).
- Ordinary nonbipartite line component: base order r≤12, m≥r by connectivity and a cycle. Again base degrees have a common parity p with rp even; m≤r times the largest integer of parity p at most r−1, divided by two; cost r/4.
- Exceptional rank at most seven: r≤m≤r(r+1)/2 and use the induced degree cap e₀=22. Exceptional rank eight: 8≤m≤36 and cost at least max(2,m/(2+e(m))).
- Petals: their ordinary base is bipartite (or a singleton) and has v₀=r−a sites if it has a≥1 petals. Owner-side size s₀ is positive, the cost is s₀, and v₀−1+2a≤m≤s₀(v₀−s₀)+2a. Here the r cap is eight. The shape screen overapproximates by not requiring a particular owner placement.

## Exact dynamic program

For each r from 1 through 23 and each m record the minimum lower cost from the component options just listed. Let D(R,j) be the least cost of a sequence of options using total rank at most R and total order exactly j. Start with D(0,0)=0 and all other D(0,j)=∞. Keep D(R−1,j) and take the minimum over a first option of rank r≤R and order m≤j with its cost plus D(R−r,j−m). This is exhaustive by deleting a first component, even if option shapes are unrealizable. In particular it is a lower bound for the cost of the actual shape. For every possible host triple (s,t,N), including its analogous bipartite parity and connectivity conditions, require st/v+D(50−v,188−N)≤36/5. For t=1,2,3 the exact replay finds no triples. It retains 20 for t=4 and 102 for t=5, hence the host's smaller side is either four or five.

The certificate also prints an optional stronger screen D(49−v,188−N) when one further ambient dimension is known to be orthogonal to every high component and to the host span (as in an enlargement by a common three-mark residual direction). This optional screen is not used unconditionally.
