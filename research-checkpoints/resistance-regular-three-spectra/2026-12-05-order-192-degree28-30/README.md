# Order 192: exclude the degree 28/30, root-3 rank-four spectrum

This checkpoint excludes degrees 28 and 30 (42 and 150 vertices) with
positive Laplacian roots 3, 24, 32 of multiplicities 4, 40, 147.
It does not resolve the full existence problem.

Run `bash replay.sh`. It checks all archive hashes, regenerates all 49,296
Gram bases, verifies each exact directional-cap decision and replays exact
contradictions on the 29,433 retained bases, including supplemental
certificates for every row marked OPEN by the initial pass. It requires
Python 3, a C++17 compiler, zstd, tar and sha256sum, not an LP solver.

The supplemental certificates use the earlier [bipartite-base reduction
and neighbor bounds](../2026-12-05-order-192-bipartite-reduction/BIPARTITE-BOUND.md).
In particular every high vertex has 5–10 low neighbors, and every base
degree is in 2–20. For high vertices i,j with integer Gram pairing
B_ij<−4, nonadjacency is impossible (it would give B_ij equal to a
nonnegative common-neighbor count minus 4). On adjacency the two
base edges share an endpoint of degree a, and B_ij+8 is the common-neighbor
count, at least a−2. Thus a≤B_ij+10≤5. A high row is a base edge with
endpoint-degree sum at least 22, so it can have at most one endpoint of
degree ≤5. Its forced high neighbors therefore all share that endpoint:
there are at most four, or at most B_ij+9 if a particular j is present.
If j is one of the mandatory basis rows, it also bounds the low-neighbor
count below by 32−20−(B_ij+10)=2−B_ij. These exact linear constraints are
added to the initial [Gram-population system](../2026-12-05-order-192-first)
by the verifier.
