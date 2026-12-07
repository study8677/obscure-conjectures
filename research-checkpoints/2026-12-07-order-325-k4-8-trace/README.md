# Order 325: trace of a complete K4,8 component

[Proof](PROOF.md), independent arithmetic replay and Lean arithmetic
certificate. This is a component restriction, not a full spectral
exclusion.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the two Cauchy–Schwarz comparisons, all allowed mark
sizes, the deficit total, and the two trace bounds. Lean checks the
cross-multiplied trace values and reports recursive axioms for all
local declarations. The geometric argument is not formalized here;
no independent Codex approval is claimed.
