# Two further exact rational sub-batches for order 192

Both rows have one low row in the selected basis. Locations within
short-screen survivors use one-based indexing.

| First pairing | Second pairing | Generated | Short exclusions | Extra certificates here |
|---:|---:|---:|---:|:---|
| 2 | unrestricted | 113,988 | 107,785 (previously reported) | Survivors 2,251–3,000 |
| 0 | 3 | 29,196 | 27,000 | Survivors 1–750 |

The new 1,500 exact lattice-group certificates are disjoint from
the [preceding certificate batch](../2026-12-05-order-192-rank5-interior-lp-first).
Neither full first-pairing partition is claimed closed.

From a complete checkout, run `bash replay.sh`. It regenerates
the cohorts, rechecks the short-dual counts, selects the specified
indices and checks the certificates. It requires C++17, patch, zstd,
tar, sha256sum and Python 3, but no numerical solver.
