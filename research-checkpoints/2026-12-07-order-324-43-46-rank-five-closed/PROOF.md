# Excluding the degree-43/46 rank-five row by integral line coordinates

Suppose a simple connected graph on 324 vertices has 22 degree-43 vertices and 302 degree-46 vertices, and Laplacian spectrum `0^1,6^5,36^38,48^280`. Write Q=`48I−L`. It is positive semidefinite, so realize it as a Gram matrix. A low vertex's vector has squared norm 5, since its diagonal in Q is 48−43.

By the [dominant high-component proposition](../2026-12-07-order-324-43-46-high-component-rank/PROOF.md), the degree-46 subgraph has a connected generalized line graph component F of rank r≥31 in its shifted adjacency matrix. Its simple base B is nonbipartite or has a petal. Let N be its order, with N≤302. The [signed-incidence model](../2026-12-07-order-324-78-79-line-rank-closed/PROOF.md) represents its Gram vectors in r coordinates: ordinary edges uw give `e_u+e_w`, and the two members of a petal at u with private index i give `e_u+e_i` and `e_u−e_i`. For the stated component these vectors span all r coordinates, by the spanning argument in the cited checkpoints.

For each low vertex ℓ take the orthogonal projection of its Gram vector onto the span of F. Identify this span with the signed-incidence coordinates. The identification is isometric because both generating families have the same Gram matrix: the norm of every linear combination is preserved, which also preserves all linear relations. Denote the projection's coordinates by y. It has `Σ_i y_i² ≤ 5`. Its inner product with each high vector is the actual adjacency bit from ℓ to that vertex, since the off-diagonal entries of Q are precisely those bits.

## Integer coordinates, and no petals

For each ordinary base edge uw, `y_u+y_w∈{0,1}`. Along each base edge the two coordinates are therefore negatives modulo integers. If the base contains an odd cycle, propagating this identity around it shows that twice any one coordinate on that cycle is an integer. If there is a petal, `y_u+y_i` and `y_u−y_i` are both in `{0,1}`, so twice its owner's coordinate is an integer. Either condition gives the same conclusion at one base vertex. Connectedness then propagates it to every base vertex, and each private coordinate has the same residue modulo integers as its petal owner. All r coordinates are thus either integers, or are all congruent to 1/2 modulo integers. The latter would give `Σ_i y_i² ≥ r/4 ≥31/4>5`. Every low projection is therefore integral.

If F had a petal, taking the difference of the two adjacency bits for any low vertex gives `2y_i∈{−1,0,1}`. As y_i is an integer, the bits are equal. The two members of this petal are nonadjacent and have identical neighbors in F by construction, none outside F among the high vertices by connected-component separation, and identical low neighbors by the bit argument. Their column difference is consequently a Laplacian eigenvector of eigenvalue 46: their adjacency columns cancel and their degrees are both 46. The assumed spectrum has no 46. Thus F is an ordinary line graph on a connected nonbipartite simple base.

## The integer budget contradicts the degree requirement

For a base vertex u define the integer `s_u = Σ_ℓ y_{ℓ,u}`, summing all 22 low projections. The high vertex of a base edge uw has `s_u+s_w` low neighbors, by summing its adjacency bits. It has `deg_B(u)+deg_B(w)−2` high neighbors, all in F. Its total degree is 46, so for every base edge
`(deg_B(u)+s_u) + (deg_B(w)+s_w) = 48`.
In a connected graph the quantities on successive vertices alternate between a value and its complement to 48. An odd cycle forces the two values equal. Therefore `deg_B(u)+s_u=24` for every base vertex.

The base has r vertices (its ordinary incidence vectors span the full base space, by the odd-cycle argument), and N edges, since these are the vertices of F. Summing gives
`24r = 2N + Σ_ℓ Σ_u y_{ℓ,u}`.
For each integer t, `t≤t²`. For each low projection, then, the sum of its coordinates is at most its squared norm, at most 5. The right side is at most `2·302+22·5=714`, while the left side is at least `24·31=744`. This contradiction excludes the stated rank-five row.

## Reusable form

If the high degree is c−2, where c is the largest Laplacian eigenvalue, and a dominant generalized line component is nonbipartite or has petals, the same projection argument applies whenever its shifted rank r is larger than four times the maximum low diagonal of `cI−L`. If c−2 is not a Laplacian eigenvalue, petals are impossible by the identical-neighbor argument. The base is then ordinary nonbipartite. In particular c must be even (the integer weighted degree is c/2), and if the base has N edges and there are L low vertices whose largest shifted diagonal is δ, it obeys `(c/2)r ≤ 2N+Lδ`.
