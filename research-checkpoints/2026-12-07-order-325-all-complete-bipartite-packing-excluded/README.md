# No all-complete-bipartite high packing in order 325 (36/37)

This checkpoint eliminates all 143 admissible profiles with
at least three non-star complete bipartite bases and otherwise
ordinary stars. Together with the preceding checkpoints for
zero, one and two non-star bases, the all-complete-bipartite
family is excluded. This does not settle the spectral row.

[Proof](PROOF.md). Run `python3 scripts/check.py` for the exact
profile census and independent 143 witness checks. In Lean
4.36.0, run `lean -DwarningAsError=true Certificate.lean`
for the scalar implications only.
