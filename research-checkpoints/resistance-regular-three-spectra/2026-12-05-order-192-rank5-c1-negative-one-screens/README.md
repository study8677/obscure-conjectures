# Exact screening of cut 1, first pairing -1

In the last order-192 spectrum, the generator gives **2,517,937**
candidate bases in this partition. The exact pipeline narrows them as follows:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 2,345,026 | 172,911 |
| [Integral population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 136,249 | 36,662 |
| [Repeated profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 6,924 | 29,738 |
| [Degree-color capacity](../2026-12-05-order-192-rank5-dual-moment-capacity) | 1,149 | 28,589 |
| [Sign-class geometry](../2026-12-05-order-192-rank5-dual-sign-class) | 286 | 28,303 |

The 2,489,634 exclusions leave 28,303 bases for later verification.
This checkpoint does not close the generator partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, checks the original survivor indices, and replays every
subsequent exact screen against its attached ledger. Requires
C++17, zstd, sha256sum and ordinary shell tools; no numerical solver.
