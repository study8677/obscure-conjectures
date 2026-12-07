# The last two-complete-bases-plus-stars overlay is excluded

[Proof](PROOF.md). Two complete K2,8 bases with four 13-edge
stars cannot occur in the order-325 degree-36/37 row. This
finishes the restricted 155-profile family with exactly two
non-star complete bipartite bases and otherwise ordinary stars.

Run `python3 scripts/check.py` to replay the low-type compatibility
tests, the activated low-degree bounds and the four exact
rational leaves. Use `lean -DwarningAsError=true Certificate.lean`
in Lean 4.36.0 for the scalar arithmetic only. This is not a
full exclusion of the spectral row.
