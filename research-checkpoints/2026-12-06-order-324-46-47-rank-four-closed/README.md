# Order 324: degree-46/47 rank-four spectrum excluded

This treats the row with roots 9, 36, 49, multiplicities 4, 51, 268, and 100 degree-47 vertices. Run `bash replay.sh` with C++20 and Python 3 to rebuild the partitioned Gram census and check all exact witnesses. This is only one spectral subcase.

The [proof](PROOF.md) explains the necessary restrictions. The twelve elementary arithmetic declarations on bound normalization also compile in pure Lean 4.36.0 (zero Mathlib) with warnings treated as errors: run `bash replay_lean.sh` using that version. [Their recursive axioms](certificates/lean-arithmetic.txt) are standard. This arithmetic module does not formalize the entire spectral argument.
