# Order 325 (36/37): even ordinary 16+28+40 packing excluded

[Proof](PROOF.md). Run `python3 scripts/check.py` to reproduce
the shape and projection census and trace comparison. In
Lean 4.36.0, `lean -DwarningAsError=true Certificate.lean`
checks the scalar conversions and packing inequality only.
This excludes one packing, not the entire spectral row.
