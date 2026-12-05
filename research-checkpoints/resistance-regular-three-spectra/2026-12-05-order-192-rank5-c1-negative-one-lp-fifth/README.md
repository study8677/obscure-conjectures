# 4,303 additional exact rational certificates

These certificates concern cut 1, first pairing -1,
in the last order-192 spectral case. Each record identifies a
zero-based index in the deterministic generator. They are
disjoint from all earlier rational certificate batches supplied
for this full partition. They do not close the whole partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the original bases, reruns the first exact screen, selects the
indices in this checkpoint, and verifies every rational
certificate. It requires C++17, Python 3, zstd, sha256sum and
ordinary shell tools, but no numerical solver.
