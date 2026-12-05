# Cut zero and first pairing −2: all 699,963 bases excluded

The [first three exact screens](../2026-12-05-order-192-rank5-c0-negative-two-screens)
leave 1,247 of the 699,963 bases in this order-192 partition.
The [capacity refinement](../2026-12-05-order-192-rank5-dual-moment-capacity)
excludes 241 of these. The attached rational lattice-group
certificates exclude the last 1,006. The entire generator
partition is closed; the full order-192 spectrum is not.

From a complete checkout, run `bash replay.sh`. It regenerates
the basis cohort, checks the survivor indices and all three
follow-up ledgers, and verifies the last 1,006 certificates
without a numerical solver. It requires C++17, Python 3, zstd,
sha256sum, and standard shell tools.
