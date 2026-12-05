# Kernel-checked termination bound for capacity propagation

The [capacity propagation invariant](../2026-12-05-order-192-rank5-lean-capacity-iteration)
shows how caps can be tightened without discarding the actual
counts, provided a feasible pattern remains. This separate pure
Lean 4.36.0 module proves termination for any deterministic,
coordinatewise nonincreasing step on natural-number caps indexed
by a finite covering list. A changed step decreases the sum by
at least one. After at most the initial sum many changes, the
next test finds a stationary vector. No monotonicity between two
different input vectors is needed.

This is a termination result, not a formalization of graph or
lattice premises or the whole order-192 exclusion. The independent
Python check enumerates all 46,656 descent maps on two-coordinate
caps in `{0,1,2}²` and all nine starts per map (419,904 instances).
It also checks an explicit path needing all four allowed changes.

Run `bash replay.sh` with Lean 4.36.0 and Python 3.10 or newer.
The Lean invocation treats warnings as errors and recursively
audits all locally generated declarations.
