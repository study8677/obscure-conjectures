# Petal components in the order-324 degree-42/43 rank-five row

If this spectral row is attainable, any generalized line high component with petals has shifted-adjacency rank at most 10. The proof couples a Laplacian moment bound with a binary distance-code bound. An appendix gives the common projection budget for high components. This does not exclude the row.

Run `bash replay.sh` with Lean 4.36.0 and Python 3. The independent Python script computes the needed character sums and budget numbers. Lean checks the integer implications without Mathlib and audits their axioms. The graph classification and geometric reduction are in [the proof](PROOF.md).
