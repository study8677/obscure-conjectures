# Exact screen for cut zero, first pairing −1

Of the 257,645 bases with no low basis row and first pairing −1 in
the last order-192 spectral case, the conditional short-dual screen
excludes 249,150. This leaves 8,495 bases; the whole partition is not
yet excluded. The attached certificate records their zero-based
row indices in the deterministic generator output.

Run `bash replay.sh` from a complete checkout. It regenerates
all 257,645 bases, reruns the exact screen, and checks the counts
and all survivor indices. It requires C++17, zstd, sha256sum and
standard shell utilities. No numerical solver is used in replay.
See the [short-dual theorem](../2026-12-05-order-192-dual-cutoff-one)
and the [shared checker](../2026-12-05-order-192-rank5-small-partitions).
