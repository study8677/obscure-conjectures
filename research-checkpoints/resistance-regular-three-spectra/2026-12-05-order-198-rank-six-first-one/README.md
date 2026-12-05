> **Correction:** The earlier rank-six permutation initializer could omit all-high bases. Use the [corrected replay](../2026-12-05-order-198-rank-six-canonical/) for current scope and counts. The separate mathematical restrictions remain unchanged.

# Three additional rank-six subpartitions resolved at order 198

For no-low bases with first product 1, second products
3 and 4 yield no basis. For one-low bases with first
product 1 and second product 2, every one of the
229,633 generated bases fails an exact capped projection
test. This does not close either first-product-1 partition
entirely.

The [rank-six basis argument](../2026-12-05-order-198-rank-six-structure/PROOF.md)
gives the structural floor, eligible bases, and the three-copy
minimum for high profiles. Run **bash replay.sh** in a full
checkout with C++17, Python 3, zstd and standard shell tools.
The replay regenerates all three subpartitions and checks
the exact witness ledger without any numerical solver.
