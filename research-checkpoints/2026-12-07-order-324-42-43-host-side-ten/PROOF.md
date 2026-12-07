# A small side in the large bipartite base

For the 42/43 rank-five row let B be the [unique large bipartite base](../2026-12-07-order-324-42-43-large-bipartite-base/PROOF.md), with side sizes s≥t, base order v=s+t∈[27,50], and N edges. These edges are the high vertices of its ordinary line component. The [projection budget](../2026-12-07-order-324-42-43-petal-rank-bound/PROOF.md) assigns it cost st/v. Every other high component has at most 24 vertices per unit cost: the nonordinary-bipartite cases have those bounds in the large-base proof, and any other ordinary bipartite base has rank at most 23 (the large one already uses at least 26 of 49), hence base order at most 24. There are 188 high vertices in total. Therefore
`st/v + (188−N)/24 ≤ 324/45`.
Equivalently `1080 st + 45v(188−N) ≤ 7776v`.

## At most six high base modes

The ordinary unsigned incidence matrix M of B has `MᵀM=2I+A(L(B))`. Its positive eigenvalues equal those of the signless Laplacian `MMᵀ`: multiplication by M and Mᵀ bijects the nonzero eigenspaces. The matrix `MᵀM` is a principal block of the whole `45I−L`, which has only six eigenvalues above 13 (45 once and 36 five times). Therefore the base signless Laplacian has at most six eigenvalues above 13.

Any set of base vertices in one side is independent there, so its principal signless block is diagonal, with the base degrees as entries. There cannot be seven vertices of degree at least 14 on one side; the supported coordinate space would give seven directions of strictly positive quadratic form after subtracting 13I. When t≥11, at most six vertices of the smaller side have degree above 13 and all degrees there are at most s. Summing degrees on that side gives the upper bound
`N ≤ U := min(188,st,6s+13(t−6))`.

Checking the two finite ranges `11≤t≤s` and `27≤s+t≤50` with `1080 st+45v(188−U)≤7776v` leaves only `s=t=14`. This is an overapproximation: using U only makes the projection inequality easier to satisfy. At this pair, the original inequality gives N≥184. Thus B differs from K₁₄,₁₄ by at most 12 missing edges.

The complete bipartite base's signless Laplacian has eigenvalues 28 (once), 14 (26 times) and 0 (once). Indeed the two side-constant coordinates give 28 and 0, and vectors summing to zero on either side give 14. Deleting an ordinary edge uv subtracts the rank-one matrix `(e_u+e_v)(e_u+e_v)ᵀ`. The intersection of the complete graph's above-13 space (dimension 27) with the kernel of the at-most-rank-12 deletion matrix has dimension at least 15. On this intersection the signless Rayleigh quotients still exceed 13, contradicting the upper bound of six modes. Hence t≤10. This is a restriction on the candidate, not its exclusion.
