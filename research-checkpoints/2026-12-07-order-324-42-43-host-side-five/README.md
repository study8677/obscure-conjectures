# Order 324, degrees 42/43: smaller base side at most five

The six-vertex smaller side of the forced ordinary bipartite base is excluded. This is a conditional subcase and leaves the spectral row open.

See [PROOF.md](PROOF.md) for the spectral-to-integer reduction. Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python independently reconstructs all 53 coarse (s,N) pairs and validates impossibility of the grouped profile assignments. Lean's kernel checks the stronger pair-surplus bounds and the closing arithmetic implications with warnings treated as errors. The surrounding spectral reduction is written mathematics.
