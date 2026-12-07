# Order 325: weighted trace bound for large odd bipartite bases

[Proof](PROOF.md), independent arithmetic checker, and Lean arithmetic
certificate. The comparison is uniform for odd connected ordinary
bipartite bases with unequal side sizes and at least 18 sites.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the mark-type differences on the stated finite test
grid (larger side 10 through 80) and the exact numerical outputs
for eight profiles. The proof derives the symbolic inequalities
without a finite-size restriction. Lean checks arithmetic for the
two highlighted trace values and reports all local recursive axiom
dependencies. No independent Codex approval is claimed.
