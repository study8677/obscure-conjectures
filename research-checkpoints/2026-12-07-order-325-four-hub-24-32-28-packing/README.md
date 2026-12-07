# Order 325: no 24＋32＋28 four-hub packing

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate for three small bipartite component types and their
packing in 36/37.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python enumerates the omission profiles and all relevant low
bit patterns, checks the deficit budgets, and verifies the exact
trace sums. Lean checks their scalar arithmetic and reports all
local recursive axiom dependencies. The entire graph argument is
not formalized and no independent Codex approval is claimed.
