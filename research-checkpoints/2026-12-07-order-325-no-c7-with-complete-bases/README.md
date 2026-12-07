# A C7 obstruction beyond the star-only target case

[Proof](PROOF.md). In order 325, degree 36/37, a packing
made solely of complete-bipartite-base components
(including stars) and cocktail-party components cannot
contain a seven-petal cocktail-party component. This
does not exclude the remaining packings in this family
or resolve the whole spectral row.

Run `python3 scripts/check.py` for the finite norm,
label and owner-count arithmetic. Run
`lean -DwarningAsError=true Certificate.lean` with
Lean 4.36.0 for the scalar implications only.
