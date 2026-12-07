# Order 325: minimum-cost E7 with at most eleven highs

[Proof](PROOF.md), exact Python replay, rational witnesses and
Lean arithmetic certificate. The result combines the new small
sizes with earlier work for a uniform genuine minimum E7 trace
charge.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python verifies all size filters, reflection orbits, basis
ranks, and rational deficit witnesses; it does not need a
numerical optimizer. Lean checks the scalar trace arithmetic
and prints all local recursive axiom dependencies. The full
root calculation is not formalized and no independent Codex
approval is claimed.
