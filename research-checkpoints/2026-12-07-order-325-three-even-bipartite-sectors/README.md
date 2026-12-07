# Order 325: dense even bipartite sector bounds

[Proof](PROOF.md), exact Python checker, and Lean arithmetic
certificate for three component types.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the 17 omitted-pair profiles, all spanning-tree
bit projections and the exact deficit bounds for three sizes.
It asserts the weakest trace values in both rows. Lean checks
the final arithmetic and reports all local recursive axiom
dependencies. The full frame and projection proofs are not
formalized here. No independent Codex approval is claimed.
