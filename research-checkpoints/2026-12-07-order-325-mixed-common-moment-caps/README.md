# Common-vector moments exclude 19 more mixed profiles

[Proof](PROOF.md). For degree 36/37 at order 325, the previous
27 mixed star/cocktail-party profiles drop to eight. This
does not settle the whole row.

Run `python3 scripts/check.py` in the umbrella repository.
It uses three earlier files of witness keys to identify these
27 profiles, generates exact low types and rational frame
constraints, then verifies nineteen sparse integer witnesses.
It does not reverify the earlier witnesses. In Lean 4.36.0,
`lean -DwarningAsError=true Certificate.lean` checks the scalar
frame inequality and the exhaustion count, not the graph proof.
