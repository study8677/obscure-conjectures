> **Correction:** The earlier rank-six permutation initializer could omit all-high bases. Use the [corrected replay](../2026-12-05-order-198-rank-six-canonical/) for current scope and counts. The separate mathematical restrictions remain unchanged.

# Another rank-six basis partition closed at order 198

The no-low first-product-2 partition is completely
excluded: 39,079 exact capacity certificates and two
empty second-product subpartitions. An additional
one-low subpartition is empty. This brings the total
to five closed first-product partitions.

[PROOF.md](PROOF.md) also proves a restriction on
generalized-line components of the high subgraph.
Run **bash replay.sh** to regenerate the arithmetic
and finite certificate checks with C++17, Python
3.9+, zstd and standard shell tools. The remaining
rank-six spectrum is not yet excluded.
