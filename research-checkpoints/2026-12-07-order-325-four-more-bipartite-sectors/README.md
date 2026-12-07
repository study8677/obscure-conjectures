# Order 325: four additional bipartite component bounds

[Proof](PROOF.md), exact Python replay and Lean arithmetic
certificate. The complete spectral rows remain open.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the finite omitted-edge profiles, the spanning-tree
projection search, the deficit counts and bounds, and the weakest
computed trace for each row and size. Lean checks the arithmetic
of those trace values with recursive axiom reports on all local
declarations. The frame geometry is not formalized here. No
independent Codex approval is claimed.
