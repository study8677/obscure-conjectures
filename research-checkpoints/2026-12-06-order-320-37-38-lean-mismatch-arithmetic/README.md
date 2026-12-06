# Lean audit of terminal projector-mismatch arithmetic

This verifies the finite two-vector projection inequalities, the two budget contradictions and the final four-star size contradiction from the [last order-320 spectrum exclusion](../2026-12-06-order-320-37-38-a4-closed/PROOF.md). It does **not** formalize the graph-to-spectrum deductions or the rational mask enumeration.

Run bash replay.sh with Lean 4.36.0. The script enforces warnings-as-errors and recursively audits every local declaration. No Mathlib is used.
