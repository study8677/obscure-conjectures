# Nine extreme-first-pairing rank-five partitions are closed

The last order-192 spectrum remains open, but nine of its
25 maximum-volume generator partitions are now fully excluded:
cut 0 with first pairing 2,3,4,5,6,7, and cut 1 with first
pairing 3,4,5. Here cut is the number of low rows in the basis.
These partitions contain 19,229 generated bases; the exact
conditional short-dual filter excludes 18,363, and the refined
frame certificates exclude all 866 survivors.
Some of these nine partitions have no bases.

Run `bash replay.sh` from a complete repository checkout.
It regenerates each specified partition, checks its exact
conditional short-dual decisions and verifies every surviving
basis by exact lattice-group frame certificates. It requires
a C++17 compiler, Python 3, zstd, tar and sha256sum. No
floating-point solver is used in the replay.

The Gram basis and pairings are as in the
[first rank-five checkpoint](../2026-12-05-order-192-rank5-short-first).
For each basis the
[conditional short-dual theorem](../2026-12-05-order-192-dual-cutoff-one)
eliminates profiles within its maximal integral covering
groups. For each surviving basis the Python checker rebuilds
every integral covering group with the appropriate allowed
profiles, then uses exact equality- or neighborhood-frame
certificates per group. The latter are checked by the
[exact compact inequality minimizer](../2026-12-05-order-192-degree29-first-batches).
