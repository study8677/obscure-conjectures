# Petal component bounds for the order-324 degree-40/43 row

A petal component with owner-side size one has at most 30 high vertices. A component with two distinct actual owners has rank at most 14. These are separate statements: the first is an order bound, not a rank-16 bound.

See [PROOF.md](PROOF.md). Run the replay script with Python 3 and Lean 4.36.0 on PATH. Python and Lean independently verify exact character-kernel bounds. Lean treats warnings as errors and prints its recursive axiom dependencies.
