# Three one-low partitions excluded at order 144

For the degree-15/16 rank-five spectrum, this checkpoint excludes
all 11,062 bases with one low-degree row and first pair product
5, 7, or 9. The generator and checker use the five-copy condition
from the [first-slice proof](../2026-12-05-order-144-rank-five-first-slice/PROOF.md).
These particular ledgers were computed using the larger basis
superset, before the later [pair floor](../2026-12-05-order-144-rank-five-dot-floor).
Run **bash replay.sh** with C++17, Python 3.9+, zstd and standard
shell tools. It checks each integer projection or Farkas
certificate, without a solver. Other partitions remain open.
