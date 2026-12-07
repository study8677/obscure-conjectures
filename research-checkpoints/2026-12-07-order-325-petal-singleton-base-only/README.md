# Order 325: petal components have singleton bases

[Proof](PROOF.md), independent exact Python replay and Lean arithmetic
certificate. Every petal base with an ordinary edge is excluded
in both rows. Single-site cocktail-party sizes remain possible
at this stage and are explicitly retained.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the eight rank-nine Gram cases and character sums
by two methods, then the seven base profiles and singleton
range. Lean checks the arithmetic contradiction and the base
and singleton bounds with recursive axiom reports. It does not
formalize all graph and character geometry. No independent
Codex approval is claimed.
