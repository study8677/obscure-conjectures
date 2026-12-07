# Order 324, degrees 30/34: rank-six spectral row excluded

No connected nonregular resistance-regular simple graph realizes the order-324 Laplacian row 0^1, 2^6, 27^68, 36^249 with degrees 30/34 in the three-positive-root search. This closes one spectral row, not the whole 324-vertex case or the conjecture.

See [PROOF.md](PROOF.md). Run the replay script with Python 3, C++17 and Lean 4.36.0 on PATH. Python generates exact degree caps and conservatively rounded cost options; C++ exhausts the rank/mode/cost packing. Lean checks the closing triangle calculation with warnings treated as errors and prints recursive axiom dependencies. The graph argument is written mathematics; this is not a fully formalized or independently approved Release.
