# Lean check of the rank-one sign-neighborhood contradiction

The finite combinatorial part of the [degree-68/69 exclusion](../2026-12-06-order-324-68-69-rank-one-closed/PROOF.md) is verified in Lean 4.36.0: degree budgets, overlap of large same-sign neighborhoods, equality of cross neighborhoods and the final low-sign contradiction. The graph-to-projector derivation of the hypotheses is not formalized here.

Run bash replay.sh with Lean 4.36.0. The script treats warnings as errors and recursively audits every local declaration. No Mathlib is used.
