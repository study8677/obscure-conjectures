# Dual-lattice cost bound for exceptional high components

A connected exceptional norm-two high component with unit-dot normalized projection has at most 56/3 vertices per unit projection cost. The bound applies to the 324-vertex degree-41/43 row and to the same normalized setup in the other rows. It is a component bound, not a row exclusion.

See [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python independently constructs the Cartan matrices, inverts them over exact rationals and replays the minimum calculations. Lean checks the scaled inverse identities and the finite ternary minimum lower bounds, with warnings treated as errors and recursive axiom dependencies printed.
