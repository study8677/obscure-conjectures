# First pairing zero, second pairing four: a closed subpartition

For the last order-192 spectrum, all 2,174 bases with one low basis
row and pairings (G_{0,1}=0), (G_{0,2}=4) are excluded.
The exact short-dual filter excludes 1,920; the accompanying
lattice-group frame certificates exclude every one of the other 254.
This closes a subpartition only, not the full first-pairing-zero
partition or the last spectral case.

Run `bash replay.sh` from a complete checkout. The included patch
restricts the existing generator by its second pairing. The replay
checks both counts and all 254 exact certificates. It requires a
C++17 compiler, patch, zstd, sha256sum and Python 3, but no numerical
solver. The [shared exact verifier](../2026-12-05-order-192-rank5-small-partitions)
and the short-dual theorem remain unchanged.
