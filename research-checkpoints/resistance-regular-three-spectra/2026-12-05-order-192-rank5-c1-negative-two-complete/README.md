# Complete exclusion: order 192, one-low first pairing −2

The second pairing in this partition is between −2 and 5.
The bounds follow from ordering the high pairings with the low
basis row and strict Cauchy–Schwarz for squared norms 4 and 8.

| Second pairing interval | Initial bases | Retained after the first screen | Final rational certificates |
|---|---:|---:|---:|
| −2 through 1 | 4,458,696 | 236,993 | 26,028 |
| 2 through 5 | 235,986 | 13,823 | 2,256 |
| Entire partition | 4,694,682 | 250,816 | 28,284 |

The intervals are disjoint and exhaust the partition. Their
retained streams agree byte-for-byte with the full original
generator and the initial screen, after shifting the right
local indexes by the left raw size.

The left interval uses the previously published prefix batches
of [2,250](../2026-12-05-order-192-rank5-c1-negative-two-prefix-lp-first)
and [2,147](../2026-12-05-order-192-rank5-c1-negative-two-prefix-lp-complete)
rational certificates and 21,631 new certificates in this package.
The [right interval](../2026-12-05-order-192-rank5-c1-negative-two-suffix-2-5-complete)
has a separate complete archive; all 2,256 rational checks there
were also replayed in pure Python.

Run `bash replay.sh` from a complete checkout with C++17, Python 3,
zstd, sha256sum and standard shell tools. It regenerates the two
intervals, checks every integer-screen outcome, and verifies
the full exact rational ledgers. It requires no numerical solver.
