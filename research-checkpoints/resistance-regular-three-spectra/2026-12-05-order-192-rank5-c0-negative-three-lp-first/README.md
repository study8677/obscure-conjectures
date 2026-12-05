# First 3,750 rational certificates at cut zero, first pairing −3

The [five exact screening passes](../2026-12-05-order-192-rank5-c0-negative-three-screens)
left 7,019 of 1,305,230 bases. This checkpoint independently
verifies 3,750 rational lattice-group certificates for a subset of
those survivors, identified by their original generator indices.
The remaining 3,269 are not decided by this checkpoint.

Run `bash replay.sh` in a complete checkout. It regenerates the
cohort, selects the specified indices and verifies all rational
certificates without a numerical solver. Requires C++17,
Python 3, zstd, sha256sum and shell tools.
