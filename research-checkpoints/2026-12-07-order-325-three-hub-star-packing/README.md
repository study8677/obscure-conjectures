# Order 325: exclude the 27＋21＋23＋13 packing

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate. This scoped result concerns three odd bipartite
bases and an ordinary star in the 36/37 candidate.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python verifies all omission profiles and bit projections, the
deficit budgets and exact trace values, and the star arithmetic.
Lean checks the final scalar identities and prints recursive
axiom dependencies on all local declarations. It does not
formalize the full graph calculation. No independent Codex
approval is claimed.
