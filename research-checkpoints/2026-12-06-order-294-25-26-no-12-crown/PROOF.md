# The fully attached weight-12 host is impossible

Apply the [sign-compression method](../2026-12-06-order-294-25-26-no-16-crown/PROOF.md) to an isolated host with six opposite pairs. Each high now has 16 low neighbors. A low selects none, exactly one of each pair, or all twelve. The number a of all-selecting lows is at most six, since each opposite pair of highs already shares ten highs and the nonedge codegree cap is 16. There are m=32−2a half-selecting lows, forming X. Write A for their adjacency matrix, D=tr(A²), q for the number of edges from X to the all-selecting lows Y, and e for the number of edges inside Y. Each Y vertex has at most thirteen low neighbors, so q+2e≤13a.

As in the [weight-14 calculation](../2026-12-06-order-294-25-26-no-14-crown/PROOF.md), the balanced m×6 sign matrix M, its Gram G, and the pendant frame B give G=20I+4B and MᵀAM=2G+92B, with B positive semidefinite of trace t=6(m/4−5). Here a half-selecting low has five common highs with each of two opposite highs, which cancel in the difference; all remaining identities in the sign-compression calculation are identical. For an adjacent high pair the known high codegree is eight, and each other opposite pair has mixed coactivation sum 16+a across its two highs. Thus the high-edge deficits at one high sum to 5[2(19−8)−(16+a)]=30−5a. Its mixed P dots sum to 16·14−42+30−5a=212−5a. Counting these sums over lows gives
`2544−60a = 6m+3D+tr(MᵀAM)/2+72a+12q+24e`.
Here each half-selecting low contributes 6(5−4)=6, an ordered edge within X contributes overlap 3 plus half the sign inner product, an all-selecting low contributes 12(10−4)=72, and the cross and all-selecting edges contribute twelve and 24. This gives D=D₀−4(q+2e), where D₀ is determined by a.

The sign compression has trace at least s=12+92t/(20+4t), with eigenvalues 2+23λ/(5+λ) over the eigenvalues λ of B. It has squared Frobenius norm at least 24+(92/5)t: for 0≤λ≤t≤18,
`(2+23λ/(5+λ))² ≥ 4+(92/5)λ`,
since the difference is λ²(437−(92/5)λ)/(5+λ)². In the orthonormal splitting into the constant direction, sign span, and remaining m−7 dimensions, the trace-zero adjacency therefore satisfies
`D ≥ F(D) = (D/m)² + 24 + (92/5)t + (D/m+s)²/(m−7).`

We sharpen the lower endpoint for a=6. Every pair in Y shares 12 highs, so its other common-neighbor budget is at most one if nonadjacent or two if adjacent. Summing over pairs gives Σ_{x∈X} C(b_x,2)+Σ_{y∈Y} C(d_y,2)≤15+e, where b_x is its number of Y neighbors and d_y is its degree inside Y. There are m=20 half-selecting lows; C(b,2)≥2b−3 for every nonnegative integer b. By Cauchy, the second sum is at least e²/3−e. Hence 2q−60+e²/3−e≤15+e, giving q+2e≤(75+6e−e²/3)/2≤51 by completing the square in e. This implies D≥300 when a=6.

For a=0, D is fixed and F(D)>D. For a=1,…,6 the exact checks at the lower endpoint from q+2e≤13a or 51 give F(D_min)>D_min and F′(D_min)>1. The derivative increases, so every allowed D is excluded. No fully attached weight-12 host exists for this spectrum.
