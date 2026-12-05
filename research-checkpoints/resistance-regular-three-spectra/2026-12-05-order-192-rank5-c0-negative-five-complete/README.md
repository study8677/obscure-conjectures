# Complete exclusion: order 192, all-high first pairing −5

The original full generator gives 3,447,944 bases in this
partition. The initial exact short-dual screen retains 83,746,
and four additional integer screens retain 10,078. Every final
survivor has an exact rational exclusion certificate.

The two earlier, disjoint prefix batches account for
[750](../2026-12-05-order-192-rank5-c0-negative-five-prefix-lp-first)
and [2,208](../2026-12-05-order-192-rank5-c0-negative-five-prefix-lp-complete)
of these certificates. This package contains the remaining
7,120, all integer-screen ledgers, the retained-stream hash,
and a replay of the entire partition.

Run `bash replay.sh` with C++17, Python 3, zstd, sha256sum,
and ordinary shell tools. It regenerates the bases, replays
all integer screens, merges the disjoint certificates by original
row index, and independently verifies the full rational ledger.
It does not require a numerical solver or close the full spectrum.
