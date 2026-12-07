# Order 324, degrees 31/34: rank-six spectral row excluded

The row 0^1, 3^6, 27^74, 36^243 with degrees 31/34 is impossible. The rank-five row with the same degree pair is distinct and is not excluded by this checkpoint.

See [PROOF.md](PROOF.md). Run the replay script with Python 3, C++17 and Lean 4.36.0. The exact integer component budget checks the no-large-base case and every possible maximal smaller side. Costs are rounded conservatively. Lean checks the closing parity, triangle and degree arithmetic with warnings treated as errors and prints its recursive axiom dependencies.
