# A paired C6 capacity bound eliminates two more mixed profiles

[Proof](PROOF.md). The earlier 29 mixed star/cocktail-party
profiles at order 325 (degree 36/37) drop to 27. Nothing here
asserts that the remaining profiles occur or that the whole
row has been excluded.

Run `python3 scripts/check.py` in this directory in the umbrella
repository. The Python checker reads the two prior lists of
witness keys to recover the batch, tests the rational cut bounds,
enumerates the allowed column types and replays two new rational
witnesses. It does not recheck the older witnesses. Lean 4.36.0
checks the scalar arithmetic with
`lean -DwarningAsError=true Certificate.lean`.
