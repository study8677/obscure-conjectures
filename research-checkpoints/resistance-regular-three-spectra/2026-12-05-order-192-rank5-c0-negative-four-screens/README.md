# Exact screening of cut 0, first pairing -4

In the last order-192 spectrum, the generator gives **2,919,358**
candidate bases in this partition. The exact pipeline narrows them as follows:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 2,842,563 | 76,795 |
| [Integral population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 71,063 | 5,732 |
| [Repeated profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 22 | 5,710 |
| [Degree-color capacity](../2026-12-05-order-192-rank5-dual-moment-capacity) | 0 | 5,710 |
| [Sign-class geometry](../2026-12-05-order-192-rank5-dual-sign-class) | 1 | 5,709 |

The 2,913,649 exclusions leave 5,709 bases for later verification.
This checkpoint does not close the generator partition.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, checks the original survivor indices, and replays every
subsequent exact screen against its attached ledger. Requires
C++17, zstd, sha256sum and ordinary shell tools; no numerical solver.
