# Order 325: three more odd bipartite sector bounds

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate for three component types.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python verifies all projected bit patterns and exact deficit and
trace values for the stated profiles. Lean checks the resulting
arithmetic and reports all local recursive axiom dependencies.
The full frame proofs are not formalized and no independent
Codex approval is claimed.
