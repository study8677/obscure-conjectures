# Order 325: two additional odd-bipartite packings excluded

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate for the 21＋35＋28 and 57＋13＋14 packings.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python independently enumerates the omission profiles and
exact low projection comparisons, recalculates the
multiplicity-weighted deficits, and checks the trace and
packing values. Lean checks the exact arithmetic and prints
all local recursive axiom dependencies. The graph argument is
not fully formalized. No independent Codex approval is claimed.
