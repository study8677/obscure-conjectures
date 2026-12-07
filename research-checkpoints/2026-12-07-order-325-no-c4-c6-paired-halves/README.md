# No C4+C6 half pair, with fourteen newly excluded mixtures

[Proof](PROOF.md). In the order-325 degree 36/37 row, a single
low cannot be half-integral on both a four-petal and a six-petal
cocktail-party component. This removes 14 of the 43 remaining
mixed star/cocktail profiles, leaving 29 in that batch.

Run `python3 scripts/check.py` in the umbrella repository.
It uses the first batch's certificate keys to locate its
survivors, enumerates the new necessary low types, and
replays all fourteen new rational separation witnesses with
standard-library Fractions. It does not recheck the old
witnesses or formalize the graph reasoning. The scalar Lean
file builds on Lean 4.36.0 with
`lean -DwarningAsError=true Certificate.lean`.
