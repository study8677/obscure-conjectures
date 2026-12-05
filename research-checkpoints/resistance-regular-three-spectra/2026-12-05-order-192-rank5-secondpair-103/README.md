# First pairing zero, second pairing three: all bases excluded

For the last order-192 spectrum, all 29,196 bases with one low basis
row and pairings (G_{0,1}=0), (G_{0,2}=3) are excluded. The
short-dual screen excludes 27,000. The [earlier exact batch](../2026-12-05-order-192-rank5-interior-lp-second)
certified the first 750 survivors. The attached exact certificates
exclude the remaining 1,446. This closes only this subpartition,
not the full first-pairing-zero partition.

Run `bash replay.sh` from a complete checkout. It regenerates the
29,196 bases, reruns the short-dual screen and verifies all 2,196
rational certificates across the two checkpoints. It requires
a C++17 compiler, patch, zstd, tar, sha256sum and Python 3.
No numerical solver is needed for replay.

The same replay also closes the 1,921 bases with first pairing 1
and second pairing 4: 1,872 short-dual exclusions and 49 attached
exact certificates. The generator gives zero bases at second
pairing 5 for each first pairing 0 and 1. Both are still
subpartitions of the last spectral case.
