# No fully attached weight-14 host

Use the [weight-16 sign-compression argument](../2026-12-06-order-294-25-26-no-16-crown/PROOF.md), now with seven opposite pairs at an isolated weight-14 host. These fourteen highs each have fourteen low neighbors. A low selects none, all fourteen, or exactly one of each pair, as before. The number a of all-selecting lows is at most two: any pair is adjacent by the low-low nonedge cap 13, and cannot have another all-selecting low as a common neighbor by their edge cap 14. Let X be the m=28−2a half-selecting lows, A its adjacency matrix, D=tr(A²), q the number of edges between X and all-selecting lows, and e the number of edges among all-selecting lows (one if a=2, zero otherwise). Since each all-selecting low has fourteen high neighbors, each has at most eleven low neighbors, including the other a−1 all-selecting lows, hence q≤a(12−a).

With the m×7 sign matrix M and G=MᵀM, all columns are balanced. The previous argument gives B=G/4−5I positive semidefinite with trace t=7(m/4−5), and
`Mᵀ A M=2G+92B.`
Indeed the pendant frame calculation and the two high contributions to Σδ_i(z)⟨x_z,e_j⟩ are unchanged; the two high codegrees of a half-selecting low with opposite roots both count six common highs now instead of seven, so they still cancel.

For adjacent highs, the codegree includes ten common highs and the P offset is five. For one high the total coactivation across the two opposite members of another pair is 14+a. Hence the two high-edge deficits total 18−(14+a)=4−a; across six other pairs the high-edge deficit sum is 24−6a. The fourteen mixed dots therefore sum to 14·14−42+24−6a=178−6a at each high. Summed instead over lows, each half-selecting low contributes base 7(6−4)=14 and each adjacent ordered half-selecting pair contributes overlap (7+sign inner product)/2. An all-selecting low contributes base 14(12−4)=112, a cross edge contributes 14 (seven in either direction), and an all-selecting edge contributes 28. Thus with W=tr(MᵀAM)=14m+92t we have
`2492−84a = 14m + (7/2)D + W/2 +112a+14q+28e.`
So D is affine decreasing in q, giving an exact interval [D_min,D_max] using its possible range above.

The seven-dimensional sign compression has trace τ≥s=14+92t/(20+4t), with all-ones direction orthogonal. Exactly as in the weight-16 proof, using the remaining m−8 dimensions, we obtain
`D ≥ F(D) = (D/m)² + s²/7 + (D/m+s)²/(m−8).`
For each a=0,1,2 the replay checks F(D_min)>D_min and F′(D_min)>1. Since the derivative is increasing, this excludes the entire allowable interval, so even a fully attached weight-14 host is impossible.
