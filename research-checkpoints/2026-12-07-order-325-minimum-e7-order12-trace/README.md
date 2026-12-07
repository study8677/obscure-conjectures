# Order 325: twelve-high minimum E7 trace

[Proof](PROOF.md), exact Python replay, rational witness file,
and Lean arithmetic certificate.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python recomputes the root-subset orbits, ranks, ordinary K2,6
recognition, all low projections and the listed rational deficit
witnesses. Lean checks final exact trace arithmetic and reports
the axiom dependencies of all local declarations. The full orbit
calculation is not formalized here. No independent Codex approval
is claimed.
