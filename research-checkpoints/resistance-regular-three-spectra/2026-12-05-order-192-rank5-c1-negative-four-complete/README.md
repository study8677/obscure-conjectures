# Complete exclusion: order 192, one-low first pairing −4

The second pairing in this partition is between −4 and 5.
Its minimum follows from the ordered first-row pairings of the
four high vertices; its maximum follows from independence and
the strict Cauchy–Schwarz bound for squared norms 4 and 8.

| Second pairing interval | Initial bases | Retained after first screen | Final rational certificates |
|---|---:|---:|---:|
| −4 through 0 | 3,139,962 | 160,265 | 7,643 |
| 1 through 5 | 295,256 | 11,274 | 538 |
| Entire partition | 3,435,218 | 171,539 | 8,181 |

The exact integer screens and rational certificates exclude both
disjoint intervals. The retained streams were also compared
byte-for-byte with the full original generator and first screen,
adding the left size to the right slice's local indexes.

This package covers the first interval with 4,374 new rational
certificates plus the two already published prefix batches of
[2,250](../2026-12-05-order-192-rank5-c1-negative-four-prefix-lp-first)
and [1,019](../2026-12-05-order-192-rank5-c1-negative-four-prefix-lp-complete)
certificates. The [other interval](../2026-12-05-order-192-rank5-c1-negative-four-suffix-1-5-complete)
was already published and is replayed separately by the same script.

Run `bash replay.sh` from a complete checkout with C++17, Python 3,
zstd, sha256sum and ordinary shell tools. It regenerates the
left interval using the exact projected-coordinate generator,
checks every integer screen, merges disjoint certificates by
original index and independently checks them using Python.
It then replays the entire right interval. No numerical solver
is needed. This closes one partition, not the last spectrum.
