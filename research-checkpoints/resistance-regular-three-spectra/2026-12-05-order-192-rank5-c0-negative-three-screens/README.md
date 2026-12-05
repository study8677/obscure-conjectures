# Exact screening of cut 0, first pairing -3

In the last order-192 spectrum, the generator gives **1,305,230**
candidate bases in this partition. The exact pipeline narrows them as follows:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 1,266,157 | 39,073 |
| [Integral population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 30,522 | 8,551 |
| [Repeated profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 1,210 | 7,341 |
| [Degree-color capacity](../2026-12-05-order-192-rank5-dual-moment-capacity) | 316 | 7,025 |
| [Sign-class geometry](../2026-12-05-order-192-rank5-dual-sign-class) | 6 | 7,019 |

The 1,298,211 exclusions leave 7,019 bases for later verification.
This checkpoint does not close the generator partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, checks the original survivor indices, and replays every
subsequent exact screen against its attached ledger. Requires
C++17, zstd, sha256sum and ordinary shell tools; no numerical solver.
