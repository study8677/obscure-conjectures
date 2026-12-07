# The last mixed star/cocktail-party packing is excluded

[Proof](PROOF.md). The last packing in the mixed star/cocktail-party
batch for order 325 (degree 36/37), namely 4 S13 + 2 C5 + 1 C6
without C5 half pairs, is impossible. This closes the specified
mixed batch only, not the entire order-325 spectral row.

`python3 scripts/check.py` recomputes the exact low types and
pair compatibility, checks the degree-count scalars and verifies
the sparse rational separation witness. It assumes the earlier
checkpoint for the reduction to one branch.
`lean -DwarningAsError=true Certificate.lean` with Lean 4.36.0
checks the scalar inequalities only.
