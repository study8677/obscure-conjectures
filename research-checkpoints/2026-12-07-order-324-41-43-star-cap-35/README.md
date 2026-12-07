# Order 324, degrees 41/43: at most 35 vertices in each large star component

An ordinary high line component from a large star base has at most 35 vertices (rather than the trivial maximum 44). This restricts but does not exclude the spectral row.

See [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python checks the rational endpoint inequalities, and Lean proves the finite interval and arithmetic lemmas, with warnings treated as errors and recursive axiom dependencies printed. The spectral and marking reductions are written mathematics.
