# Order 325: incompatibility of two bipartite components

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate. It rules out K5,9 together with the odd 3-by-37
base of 39 edges in the 36/37 row. The complete row remains open.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python constructs and checks the two families of projected bit
patterns, verifies the triangle arithmetic and fourteen joint
scalar inequalities, and replays the exact contradiction.
Lean checks the scalar margins and prints all local recursive
axiom dependencies. The full graph argument is not formalized
and no independent Codex approval is claimed.
