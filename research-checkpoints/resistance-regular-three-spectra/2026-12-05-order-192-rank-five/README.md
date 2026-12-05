# Order 192: exclude the degree 17/18, rank-five case

Exact finite result, not a resolution of the existence problem. This
checkpoint excludes degrees 17/18 (68 and 124 vertices), with positive
Laplacian eigenvalues 4, 12, 20 and multiplicity five at 4. It covers
all low-row types, not just the [square residual subcase](../2026-12-05-order-192-square-residual).

Run `bash replay.sh` in a full repository checkout. It verifies chunk and
archive digests, uses the [original exact Gram generator and cap/Farkas
verifiers](../2026-12-05-order-192-first) to regenerate every basis,
replays all 28,031 cap decisions, then checks certificates for all
25,274 remaining rows. The script rejects an incomplete ledger or
any OPEN row. It needs Python 3, a C++17 compiler, zstd, tar and sha256sum,
not the numerical LP solver used to find candidate certificates.
