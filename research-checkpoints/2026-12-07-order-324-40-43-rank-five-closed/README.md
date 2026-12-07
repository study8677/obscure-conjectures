# Order 324, degrees 40/43: spectral row excluded

No connected nonregular resistance-regular simple graph realizes the order-324 Laplacian row 0^1, 3^5, 36^75, 45^243 with degrees 40/43 in the three-positive-root search. This closes one row, not the remaining 324-vertex cases or the conjecture.

See [PROOF.md](PROOF.md), whose inputs include the verified component packing. Run the replay script with Python 3 and Lean 4.36.0 on PATH. The two checks verify the closing arithmetic and co-mark table. Lean treats warnings as errors and prints recursive axiom dependencies. The graph proof is written mathematics; this is not a fully formalized or independently approved Release.
