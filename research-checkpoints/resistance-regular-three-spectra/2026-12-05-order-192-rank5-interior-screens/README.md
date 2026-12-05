# Exact short-dual screens for two interior rank-five partitions

For the remaining degree-21/22 order-192 spectrum, these
two partitions contain 234,668 bases. The exact conditional short-dual
screen eliminates 225,673. The residual 8,995 cases are not excluded
in this checkpoint.

| Low basis rows | First pairing | Bases | Excluded | Remain |
|---:|---:|---:|---:|---:|
| 0 | 0 | 120,680 | 117,888 | 2,792 |
| 1 | 2 | 113,988 | 107,785 | 6,203 |

Run `bash replay.sh` from a complete checkout. It requires C++17,
zstd, sha256sum and ordinary shell utilities. The program regenerates
both exact ledgers, compares them line by line with the supplied
archives, and verifies the counts. No floating-point solver is used.
See the [conditional short-dual theorem](../2026-12-05-order-192-dual-cutoff-one)
and the [earlier fully checked partitions](../2026-12-05-order-192-rank5-small-partitions).
