# Order 324, degree 78/79: spectral row excluded

The large high-degree component would have minimum degree 55 but rank at most 28 in its shifted adjacency matrix. Generalized line graph structure bounds its maximum degree by 54, a contradiction. See the [analytic proof](PROOF.md), which uses the standard classification of connected graphs of least adjacency eigenvalue at least −2.

Run `bash replay.sh` with Python 3 and Lean 4.36.0. Python checks all allowable base-size/petal-count bounds and independently verifies the rank and degree formulas on every connected labeled simple base of order at most four with 0–2 petals per base vertex. Lean checks the integer implications used in the contradiction, with no Mathlib and a recursive axiom report. Neither script formalizes or reproves the classification theorem. This result excludes only the stated row.
