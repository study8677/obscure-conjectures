# First pairing 2, cut 1: all 113,988 bases excluded

For the last order-192 spectrum, all bases with one low basis row
and first pairing 2 are excluded. The exact short-dual filter
excludes 107,785. The [first batch](../2026-12-05-order-192-rank5-interior-lp-first)
and [second batch](../2026-12-05-order-192-rank5-interior-lp-second)
exclude 2,250 additional cases in this partition. The certificates
here exclude the remaining 3,953.

Run `bash replay.sh` from a complete checkout. It regenerates all
113,988 bases, reruns the exact filter and checks all 6,203 exact
lattice-group certificates from the three sets of
certificates inside this checkout. No numerical solver is needed.
Requires C++17, Python 3, zstd, tar, sha256sum and ordinary shell
utilities. The result covers one whole generator partition, not the
whole remaining spectral case.
