# Exact screening of cut 1, first pairing -4, second pairings 1 through 5

In the last order-192 spectrum, the generator gives **295,256**
candidate bases in this second-pairing interval. Indexes start at zero
in this slice and are not whole-partition indexes. The exact pipeline narrows them as follows:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 283,982 | 11,274 |
| [Integral population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 10,691 | 583 |
| [Repeated profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 25 | 558 |
| [Degree-color capacity](../2026-12-05-order-192-rank5-dual-moment-capacity) | 8 | 550 |
| [Sign-class geometry](../2026-12-05-order-192-rank5-dual-sign-class) | 12 | 538 |

The 294,718 exclusions leave 538 bases for later verification.
All 538 survivors also have independently checked exact rational
certificates. This excludes all 295,256 bases in the slice,
not the entire first-pairing partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, checks the original survivor indices, and replays every
subsequent exact screen against its attached ledger, then checks all
remaining rational certificates in Python. Requires C++17, Python 3,
zstd, sha256sum and ordinary shell tools; no numerical solver.
