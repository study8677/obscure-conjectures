# Order 325: odd 3-by-13 and 4-by-12 sector bounds

[Proof](PROOF.md), exact Python replay and Lean arithmetic
certificate. The complete spectral rows remain open.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the omission profile enumeration and minimum degree
filter, enumerates the bit projections, accumulates the exact
deficit bounds, and asserts the weakest trace values per size and
row. Lean checks the arithmetic behind these values and reports
recursive axioms for all its declarations. The frame and enumeration
arguments are not formalized here. No independent Codex approval
is claimed.
