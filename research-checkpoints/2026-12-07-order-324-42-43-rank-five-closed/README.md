# Order 324, degrees 42/43: rank-five spectral row excluded

No connected nonregular resistance-regular simple graph realizes the order-324 Laplacian row `0^1,9^5,32^43,45^275` with degrees 42/43 in the three-positive-root search. This eliminates one spectral row, not the whole 324-vertex case, the three-root case, or the conjecture.

Read [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python computes both rank/cost budgets, classifies the remaining outside-component shapes, checks the rational residual bounds, and independently checks the final partition. Lean checks the listed arithmetic lemmas and the group-partition certificate with warnings treated as errors and prints recursive axiom dependencies. The spectral and geometric steps are written proofs. This is a research-progress checkpoint, not a formalized proof of the full classification or an independently approved Release.
