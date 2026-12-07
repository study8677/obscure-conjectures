# Order 324, degrees 42/43: six-side weighted degree

In the six-vertex-side case, the larger side's weighted degree is exactly 14 and its sites split into at most six groups of identical projections onto the 36-eigenspace. This is a reduction, not an exclusion of the six-side case or any whole spectral row.

See [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python exactly replays the necessary parameter inequalities and shape count with rational arithmetic. Lean checks four arithmetic lemmas with warnings treated as errors and prints their recursive axiom dependencies. The surrounding spectral argument is in the written proof, not fully formalized.
