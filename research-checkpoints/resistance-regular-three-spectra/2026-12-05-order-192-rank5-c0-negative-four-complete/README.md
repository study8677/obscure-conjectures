# Cut 0, first pairing -4: complete exclusion

All 2,919,358 bases in this one partition of the last order-192
candidate spectrum are excluded. The [five exact screens](../2026-12-05-order-192-rank5-c0-negative-four-screens) left
5,709 survivors; each now has an independently checked exact
rational lattice-group certificate. This does not exclude the
whole candidate spectrum.

Run `bash replay.sh` from a complete checkout. It regenerates all
bases, replays the integer screens, and checks every indexed
rational certificate with the pure-Python checker. Requires C++17,
Python 3, zstd, sha256sum and shell tools, but no numerical solver.
