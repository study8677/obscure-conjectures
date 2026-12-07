# Order 325: excluding two further ordinary bipartite packings

For the degree 36/37 row, the specified 24+30+30 and 20+32+32
ordinary bipartite packings are impossible. These are scoped
component cases, not an exclusion of the entire spectrum.

See [Proof](PROOF.md) and replay from this directory:

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

The standard-library Python script enumerates all five specified
base profile classes, enumerates the necessary column patterns
with two spanning-tree roots, verifies rational trace bounds,
and checks the packing sums. Lean 4.36.0 checks the trace
conversions and packing arithmetic only. This checkpoint neither
formalizes the full graph argument nor claims Codex approval.
