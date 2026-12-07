# Order 324, degrees 41/43: a large ordinary bipartite base is necessary

For the row `0^1,4^5,36^78,45^240` with degree classes 41 and 43, some high component must be the ordinary line graph of a bipartite base on at least 26 vertices. A petal component with owner-side size one has rank at most 13. This is a structural reduction, not an exclusion of the row.

See [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python independently verifies the finite weighted component bounds, character-sum constants, and global contradiction. Lean checks the two finite tables and closing arithmetic, treats warnings as errors and prints recursive axioms. The graph and spectral reductions are written mathematics.
