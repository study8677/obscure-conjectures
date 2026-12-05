# Three exact screens at cut zero, first pairing −2

For the last order-192 spectrum, the generator gives 699,963 bases
with no low basis row and first pairing −2. The previous methods
exclude these in stages:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 682,063 | 17,900 |
| [Integral dual population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 15,707 | 2,193 |
| [Fixed-point profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 946 | 1,247 |

These total 698,716 exact exclusions. This is not a full closure
of the partition. The attached certificates record the original
survivor indices and every decision of the two subsequent screens.

Run `bash replay.sh` from a complete checkout. It regenerates
all rows, reruns the three exact screens and compares their
counts, survivor indices and decision ledgers. Requires C++17,
zstd, sha256sum and shell tools. No numerical solver is used.
