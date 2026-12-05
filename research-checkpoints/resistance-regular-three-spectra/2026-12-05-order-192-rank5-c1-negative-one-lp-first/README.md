# First 2,250 exact rational certificates at cut one, first pairing −1

The [exact screens](../2026-12-05-order-192-rank5-c1-negative-one-screens)
left 28,303 of the partition's 2,517,937 bases. This checkpoint
independently checks 2,250 rational lattice-group certificates,
identified by their original generator indices. It is not a
closure of the whole partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the basis cohort, selects the specified indices, and verifies
the exact certificates. It requires C++17, Python 3, zstd,
sha256sum and ordinary shell tools, without a numerical solver.
