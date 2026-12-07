# Order 325 (36/37): the even 4-by-7 / 4-by-10 / 4-by-10 packing

[Proof](PROOF.md). Run `python3 scripts/check.py` to reproduce
the profile and projection enumeration and exact trace bounds.
Run `lean -DwarningAsError=true Certificate.lean` on Lean 4.36.0
to check the trace conversions and packing arithmetic only.
This rules out one packing, not the row.
