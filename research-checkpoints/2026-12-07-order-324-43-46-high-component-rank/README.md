# High components in the order-324 43/46 rank-five row

Conditional on this spectral row being attainable, the high-degree subgraph has exactly one generalized line graph component, of rank at least 31 and order at least 250. Its other components, if any, are exceptional; there are at most two. This does not exclude the row.

Run `bash replay.sh` with Python 3 and Lean 4.36.0. Python independently checks the finite host-size and rank-budget arithmetic and the exceptional degree bound by enumerating the 240 roots of E8 in scaled integer coordinates. Lean verifies the integer implications (zero Mathlib, warnings as errors); it does not reprove the graph classification or its application in [the proof](PROOF.md).
