# Two remaining mixed profiles cannot have a C5 pair

[Proof](PROOF.md). The overlays K2,8 + S11 + S13 +
2 C5 + 2 C6 and K2,8 + 2 S13 + 3 C5 + C6 can survive only
without a C5 half pair. Both zero-pair branches remain open.

Run `python3 scripts/check.py` to reproduce the sparse
integer witnesses against every rational low type.
Run `lean -DwarningAsError=true Certificate.lean` under
Lean 4.36.0 to check the scalar implications only.
