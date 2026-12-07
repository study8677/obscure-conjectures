# Order 325: minimum-cost E8 sections with 22 or 23 highs

The [proof](PROOF.md) certifies that a rank-eight section with 23
high vertices has ordinary coordinates, and gives positive
fractional middle-trace costs for sections with 22. These are
scoped restrictions, not complete spectral exclusions.

Replay with Python 3.10+ and Lean 4.36.0:

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the two omission-orbit classifications, the relative
degree conditions, the 23-high ranks and ordinary coordinate
certificates, the affine search for 22-high trace deficits and their
coordinate certificates, and the numerical trace bounds, matching
[certificate.json](certificate.json). Lean checks the arithmetic
deficit bounds and cross-multiplied trace values and reports
recursive axioms for all local declarations. The orbit and frame
arguments are not fully formalized in Lean. No independent Codex
approval is claimed.
