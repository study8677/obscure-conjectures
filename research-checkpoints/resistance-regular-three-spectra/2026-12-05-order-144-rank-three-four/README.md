# Two further order-144 spectra excluded

| Degrees | Roots | Rank at smallest positive root | Basis exclusions |
|---|---|---:|---:|
| 23/24 | 4,18,26 | 3 | 184 |
| 21/22 | 2,18,24 | 4 | 14,678 |

The [proof](PROOF.md) specifies exact Gram basis coverage. The
attached ledgers use projection or rational Farkas certificates.
Run `bash replay.sh` from a full checkout with C++17, Python 3.9+
and zstd. The checker does not run a numerical solver. Only the
rank-five degree-15/16 case remains after this checkpoint and the
earlier [signed rank-one](../2026-12-05-order-144-rank-one-signed)
and [zero-support rank-two](../2026-12-05-order-144-rank-two-zero)
checkpoints; there is no order-144 exclusion yet.
