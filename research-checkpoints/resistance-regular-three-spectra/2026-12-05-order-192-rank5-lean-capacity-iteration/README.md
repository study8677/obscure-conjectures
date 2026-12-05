# Kernel-checked capacity propagation

This pure Lean 4.36.0 module formalizes one component of the
[rank-five capacity screen](../2026-12-05-order-192-rank5-dual-moment-capacity).
For every coordinate, the envelope is the maximum cap over all
remaining population patterns. If the true counts satisfy the
current caps and one of those patterns, tightening each cap to
the smaller of its current value and the envelope preserves the
true counts. The same invariant survives any finite number of
rounds, including when possible patterns depend on the current
caps. An empty pattern list is a contradiction under that
invariant; it is not treated as a valid all-zero pattern.

The theorem assumes that a valid pattern is among the listed
ones at each round. It does not formalize how the graph or lattice
imposes those patterns, fixed-point termination, or the full
order-192 problem.

Run `bash replay.sh` with Lean 4.36.0 and Python 3.10 or newer.
The script runs Lean with warnings as errors and audits every
declaration produced by the module. The independent Python
script checks all 41,472 triples of two-coordinate actual counts,
caps and subsets of nine patterns on `{0,1,2}²`, including nine
empty-list cases. It also checks 8,000 reproducibly seeded rounds,
in 1,000 eight-round sequences with a planted feasible pattern.
