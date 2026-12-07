# Order 325 (36/37): the local window for odd three-hub bases

[Proof](PROOF.md). Run `python3 scripts/check.py` to enumerate
the locally admissible sizes and hub profiles by constructing
their base edges. Run `lean -DwarningAsError=true Certificate.lean`
with Lean 4.36.0 to check the integer interval-filling argument.
This is a classification under local tests, not a classification
or existence claim for a full resistance-regular graph.
