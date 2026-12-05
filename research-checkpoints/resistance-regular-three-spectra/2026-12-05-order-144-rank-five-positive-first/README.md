# Exact exclusions with positive first Gram product at order 144

For the remaining rank-five case (degrees 15/16 and roots
2, 12, 18), this checkpoint closes the basis partitions with
no low basis row and first product 3, 5, 7, 9, or 11. The exact
ledgers account for all 3,141 bases across those five partitions.
It does not close partitions with a smaller first product or
any partition with one low basis row.

The [first slice proof](../2026-12-05-order-144-rank-five-first-slice/PROOF.md)
provides the Gram enumeration and five-copy condition.
Each certificate violates either a necessary scalar projection
bound or an exact linear constraint on profile populations
and, where used, neighbors of the basis vertices. Run
**bash replay.sh** from a complete checkout with C++17,
Python 3.9+ and zstd. No numerical solver runs in replay.
