# Order 325 (36/37): an E7 size and trace bound at squared norm 7/2

[Proof](PROOF.md). `python3 scripts/check.py` exactly regenerates
the root fixture, verifies its triple labeling, computes independence,
checks the size/rank census and the projection bound, and verifies a
separate small odd bipartite exclusion. Lean 4.36.0 checks the scalar
arithmetic with `lean -DwarningAsError=true Certificate.lean`.
This is a component checkpoint, not a solution of the row.
