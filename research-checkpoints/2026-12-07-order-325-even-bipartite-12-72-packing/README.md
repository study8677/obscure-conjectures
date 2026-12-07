# Order 325: incompatibility of two even bipartite components

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate for the 12＋72 high-vertex packing.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python verifies the exact projected patterns, deficit bounds,
and resulting trace values. Lean checks the final scalar
arithmetic with recursive axiom reports on all local
declarations. The full projection argument is not formalized
and no independent Codex approval is claimed.
