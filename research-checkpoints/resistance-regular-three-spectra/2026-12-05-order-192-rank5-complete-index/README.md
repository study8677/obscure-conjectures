# Complete exclusion of the final rank-five order-192 spectrum

This index covers degrees 21 and 22, with positive Laplacian
eigenvalues 4, 16, and 24 and multiplicity five at 4. All 25
maximum-volume generator partitions have exact exclusions.
The [coverage argument](PROOF.md) identifies the complete
partition grid and the generator's determinant bound.

| Low rows in basis | First pairing | Replay |
|---:|---:|---|
| 0 | −6 | [Exact replay](../2026-12-05-order-192-rank5-c0-negative-six-complete) |
| 0 | −5 | [Exact replay](../2026-12-05-order-192-rank5-c0-negative-five-complete) |
| 0 | −4 | [Exact replay](../2026-12-05-order-192-rank5-c0-negative-four-complete) |
| 0 | −3 | [Exact replay](../2026-12-05-order-192-rank5-c0-negative-three-complete) |
| 0 | −2 | [Exact replay](../2026-12-05-order-192-rank5-c0-negative-two-complete) |
| 0 | −1 | [Exact replay](../2026-12-05-order-192-rank5-c0-negative-one-complete) |
| 0 | 0 | [Exact replay](../2026-12-05-order-192-rank5-c0-zero-closed) |
| 0 | 1 | [Exact replay](../2026-12-05-order-192-rank5-c0-positive-one) |
| 0 | 2 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 0 | 3 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 0 | 4 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 0 | 5 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 0 | 6 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 0 | 7 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 1 | −5 | [Exact replay](../2026-12-05-order-192-rank5-first-complete) |
| 1 | −4 | [Exact replay](../2026-12-05-order-192-rank5-c1-negative-four-complete) |
| 1 | −3 | [Exact replay](../2026-12-05-order-192-rank5-c1-negative-three-complete) |
| 1 | −2 | [Exact replay](../2026-12-05-order-192-rank5-c1-negative-two-complete) |
| 1 | −1 | [Exact replay](../2026-12-05-order-192-rank5-c1-negative-one-complete) |
| 1 | 0 | [Exact replay](../2026-12-05-order-192-rank5-c1-zero-complete) |
| 1 | 1 | [Exact replay](../2026-12-05-order-192-rank5-c1-positive-one-complete) |
| 1 | 2 | [Exact replay](../2026-12-05-order-192-rank5-first-pairing-two-complete) |
| 1 | 3 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 1 | 4 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |
| 1 | 5 | [Exact replay](../2026-12-05-order-192-rank5-small-partitions) |

Run `bash replay.sh --check-index` in the complete checkout to
check the full grid and resolve all 25 certificate paths.
Use `bash replay.sh CUT FIRST_PAIRING` for one row, or
`bash replay.sh` for every distinct certificate package.
Some packages are used by multiple rows and are replayed once.
The full replay may take substantial time and disk space.

This is a finite exact exclusion of that spectrum, not a proof
that the conjecture holds at all orders. It does not extend a
consecutive lower bound past any unresolved smaller order.
The certificate system is not a complete Lean formalization
and does not claim independent Codex approval.
