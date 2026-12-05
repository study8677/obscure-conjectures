# Exact screening of cut 1, first pairing -3, second pairings 0 through 5

In the last order-192 spectrum, the generator gives **1,008,922**
candidate bases in this second-pairing interval. Indexes start at zero
in this slice and are not whole-partition indexes. The exact pipeline narrows them as follows:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 939,400 | 69,522 |
| [Integral population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 61,085 | 8,437 |
| [Repeated profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 1,065 | 7,372 |
| [Degree-color capacity](../2026-12-05-order-192-rank5-dual-moment-capacity) | 130 | 7,242 |
| [Sign-class geometry](../2026-12-05-order-192-rank5-dual-sign-class) | 177 | 7,065 |

The 1,001,857 exclusions leave 7,065 bases for later verification.
All 7,065 survivors also have independently checked exact rational
certificates. This excludes all 1,008,922 bases in the slice,
not the entire first-pairing partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, checks the original survivor indices, and replays every
subsequent exact screen against its attached ledger, then checks all
remaining rational certificates in Python. Requires C++17, Python 3,
zstd, sha256sum and ordinary shell tools; no numerical solver.
