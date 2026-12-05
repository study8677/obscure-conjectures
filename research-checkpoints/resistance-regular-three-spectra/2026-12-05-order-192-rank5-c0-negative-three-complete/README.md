# Cut zero and first pairing −3: all 1,305,230 bases excluded

The [five exact screening passes](../2026-12-05-order-192-rank5-c0-negative-three-screens)
leave 7,019 of the 1,305,230 bases in the last order-192 spectrum's
partition with no low basis row and first pairing −3. Every one of
the survivors is excluded by an exact rational lattice-group
certificate. The first 3,750 are in the [prior numeric batch](../2026-12-05-order-192-rank5-c0-negative-three-lp-first); the attached archive covers the last 3,269. This closes the whole generator partition, not the
entire last spectrum.

From a complete checkout, run `bash replay.sh`. It regenerates the
cohort, verifies every screening ledger, then checks all 7,019
rational certificates without a numerical solver. Requires C++17,
Python 3, zstd, sha256sum and ordinary shell utilities.
