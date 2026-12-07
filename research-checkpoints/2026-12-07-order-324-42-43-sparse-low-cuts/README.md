# Sparse low adjacency to the large 42/43 bipartite base

Conditional on the order-324 42/43 rank-five row, the [large ordinary bipartite base](../2026-12-07-order-324-42-43-large-bipartite-base/PROOF.md) has at least 27 vertices. On this base every low vertex's adjacency to its high edges is specified by an integer potential constant except for at most three sites, with deviations only ±1. Any edge to which the low vertex is adjacent meets one of these sites. This does not exclude the row.

Run `bash replay.sh` with Lean 4.36.0 and Python 3. Python checks the size and variance inequalities for every possible base rank in this row. Lean proves the integer implications without Mathlib; the projected-coordinate reduction is in [the proof](PROOF.md).
