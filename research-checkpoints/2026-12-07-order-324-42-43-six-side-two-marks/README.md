# Order 324, degrees 42/43: six-site-side reduction

If the forced large ordinary bipartite base has smaller side of size six, then every low has at most two marks, all marks are positive, the base degrees are even, the larger side has size 22–35, and the larger-side weighted degree is 13–16. This is a reduction, not an exclusion of the six-side case, the spectral row, or the conjecture.

Read [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH: Python replays the exact shape enumeration and rational inequalities, and Lean checks the five named arithmetic lemmas with warnings treated as errors and prints their recursive axiom sets. The spectral argument is written mathematics, not a formalized classification. Expected stdout for each checker is in [certificates](certificates/).
