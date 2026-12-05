> **Correction:** The earlier rank-six permutation initializer could omit all-high bases. Use the [corrected replay](../2026-12-05-order-198-rank-six-canonical/) for current scope and counts. The separate mathematical restrictions remain unchanged.

# Four rank-six basis partitions closed at order 198

With no low basis row, first pair product 3 has 1,454
exact projection exclusions and first product 4 has no
admissible basis. With one low basis row, first product
2 has 163,722 independently verified capped projection
exclusions and first product 3 is empty.

The [structural reduction](../2026-12-05-order-198-rank-six-structure/PROOF.md)
gives the basis determinant threshold and the three-copy
minimum for a high profile. This replay deliberately uses
the wider bound −2 on low–low dots, so every viable
basis from the sharper bound is also included. It extends
the integer basis and witness checkers from five to six
coordinates. Every integer moment witness is checked in
the full dimension.

Run **bash replay.sh** with C++17, Python 3.9+, zstd and
standard shell tools to verify all four partitions without
a numerical solver. Other rank-six partitions remain open.
