# Order 325 (36/37): ordinary 15+26+43 packing excluded

[Proof](PROOF.md). Run `python3 scripts/check.py` to reproduce
the profile enumeration, exact projected columns and trace
bound. In Lean 4.36.0, run
`lean -DwarningAsError=true Certificate.lean` to check the
arithmetic conversions and packing inequality only. The
full candidate row is not excluded.
