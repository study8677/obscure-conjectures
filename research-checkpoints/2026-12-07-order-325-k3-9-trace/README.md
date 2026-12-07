# Order 325: K3,9 trace bound

[Proof](PROOF.md), exact Python arithmetic replay and Lean arithmetic
certificate for the complete bipartite K3,9 component bound.
The full spectral rows remain open.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the comparison across all allowed mark sizes and both
trace values. Lean checks the cross-multiplied values with recursive
axiom reports; it does not formalize the frame geometry. No independent
Codex approval is claimed.
