# Exact screening of cut 1, first pairing -2, second pairings 2 through 5

In the last order-192 spectrum, the generator gives **235,986**
candidate bases in this second-pairing interval. Indexes start at zero
in this slice and are not whole-partition indexes. The exact pipeline narrows them as follows:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 222,163 | 13,823 |
| [Integral population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 11,285 | 2,538 |
| [Repeated profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 218 | 2,320 |
| [Degree-color capacity](../2026-12-05-order-192-rank5-dual-moment-capacity) | 56 | 2,264 |
| [Sign-class geometry](../2026-12-05-order-192-rank5-dual-sign-class) | 8 | 2,256 |

The 233,730 exclusions leave 2,256 bases for later verification.
All 2,256 survivors also have independently checked exact rational
certificates. This excludes all 235,986 bases in the slice,
not the entire first-pairing partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, checks the original survivor indices, and replays every
subsequent exact screen against its attached ledger, then checks all
remaining rational certificates in Python. Requires C++17, Python 3,
zstd, sha256sum and ordinary shell tools; no numerical solver.
