# Another 2,250 rational certificates in cut one, first pairing zero

This partial checkpoint verifies 2,250 original generator indices
for the order-192 partition with one low basis row and first
pairing zero. It is disjoint from the 750 bases of this partition
certified in the [preceding rational batch](../2026-12-05-order-192-rank5-c1-zero-c0-negone-lp-batch).
The entire first-pairing-zero partition is not closed.

Run `bash replay.sh` from a complete checkout. It regenerates
the cohort, selects the specified indices, and checks every
rational certificate without a numerical solver. It requires
C++17, Python 3, zstd, sha256sum and standard shell utilities.
