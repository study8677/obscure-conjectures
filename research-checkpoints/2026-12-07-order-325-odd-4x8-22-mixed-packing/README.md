# Order 325: the cocktail, two odd 4-by-8s and two stars cannot coexist

[Proof](PROOF.md). Run `python3 scripts/check.py` to reproduce
the base and low projection enumeration and the exact packing
calculation. Run `lean -DwarningAsError=true Certificate.lean`
in Lean 4.36.0 for the scalar arithmetic certificate only.
This does not resolve the degree 36/37 row.
