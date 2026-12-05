# Exact screens at cut one, first pairing zero

For the last order-192 spectrum, the generator gives 1,298,374
bases with one low basis row and first pairing zero. The exact
screens exclude them in stages:

| Stage | Excluded | Survive |
|---|---:|---:|
| Conditional short-dual cut | 1,187,181 | 111,193 |
| [Integral dual population counts](../2026-12-05-order-192-rank5-dual-moment-counts) | 89,286 | 21,907 |
| [Fixed-point profile pruning](../2026-12-05-order-192-rank5-dual-moment-fixed-point) | 6,022 | 15,885 |
| [Capacity tightening](../2026-12-05-order-192-rank5-dual-moment-capacity) | 1,141 | 14,744 |

These total 1,283,630 exact exclusions. Some exclusions overlap
earlier second-pairing checkpoints. The 14,744 survivors are
not decided by this checkpoint.

Run `bash replay.sh` from a complete checkout. It regenerates
all rows, reruns the four screens, checks the original survivor
indices, and compares every subsequent decision. Requires
C++17, zstd, sha256sum and standard shell tools. No numerical solver
is used in replay.
