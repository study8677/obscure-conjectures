# Order 325: two bipartite sector bounds

The [proof](PROOF.md) treats complete K2,8 and the odd degree
3-by-11 base of 27 edges. It gives fractional middle-trace lower
bounds, not complete spectral exclusions.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

The exact standard-library Python script enumerates all admissible
spanning-tree bit patterns, filters and tests the projected inequalities
and exception counts, and checks the exact output bounds. Lean checks
their arithmetic via cross multiplication and reports recursive
axioms for all its declarations. The frame argument and enumeration
are not fully formalized, and no independent Codex approval is claimed.
