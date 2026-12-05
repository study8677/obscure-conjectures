# Complete exclusion: order 192, one-low first pairing −3

In this partition the second pairing is an integer from −3
through 5. The lower bound follows from the ordered high
pairings with the low vertex, and the upper bound follows
from strict Cauchy–Schwarz for independent vectors of squared
norms 4 and 8.

| Second pairing interval | Retained after first screen | Final rational certificates |
|---|---:|---:|
| −3 through −1 | 195,545 | 25,241 |
| 0 through 5 | 69,522 | 7,065 |

The two intervals are disjoint and exhaust all 3,824,278 bases in
this partition. Their retained streams, with the right indexes
shifted by the left slice size, agree byte-for-byte with the original
whole generator and first screen.
In the first interval, four further integer screens exclude
170,304. The exact rational ledger consists of the previous
[3,750](../2026-12-05-order-192-rank5-c1-negative-three-prefix-lp-first)
and [2,340](../2026-12-05-order-192-rank5-c1-negative-three-prefix-lp-complete)
prefix records and 19,151 new records. The left initial
stream ends before the first emitted row with second pairing
0, and its original left IDs are preserved. The
[right interval](../2026-12-05-order-192-rank5-c1-negative-three-suffix-0-5-complete)
was independently archived and uses its own local IDs.

Run `bash replay.sh` with C++17, Python 3, zstd, sha256sum,
and ordinary shell tools. It regenerates the left interval,
checks every exact screen and certificate, then replays the
right interval. No numerical solver is needed. This closes
one partition, not the whole spectral case.
