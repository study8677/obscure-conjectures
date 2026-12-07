# Petal components have rank at most eight and just one owner

For the order-324 degree-42/43 rank-five spectral row, the previous petal rank bound 10 improves to 8. Moreover every component with petals puts all its petals at a single base vertex. The row remains open.

Run `bash replay.sh` using Python 3 and Lean 4.36.0. Both compute the coefficients directly. The Python replay uses exact rational arithmetic and no optimizer, and Lean checks the scaled integer certificates without Mathlib. See the [geometric reduction](PROOF.md).
