# Order 325: minimum-cost E8 sections with 20 or 21 highs

[Proof](PROOF.md), exact checker, and Lean arithmetic certificate.
The result recognizes all rank-eight 21-high sections as ordinary
and bounds the trace of 20-high sections. Neither entire
spectral row is excluded.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Expect Python to take roughly a minute or two, depending on CPU.
It computes the omission orbits, both low-projection enumerations,
the rank and ordinary-coordinate checks, forced-orientation degree
filters, and the numerical trace bounds. It checks the resulting
counts against [certificate.json](certificate.json). Lean checks
only the final deficit and trace arithmetic and reports all local
recursive axiom dependencies. No independent Codex approval is claimed.
