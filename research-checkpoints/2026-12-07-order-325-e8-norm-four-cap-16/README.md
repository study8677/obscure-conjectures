# Order 325 (36/37): tightening the norm-four E8 cap

[Proof](PROOF.md). This sharpens the earlier generic size cap:
no genuine rank-eight section of this kind can have 17 or
more highs in this spectral row. Run `python3 scripts/check.py`
for the exact normalized census and rank checks. Use Lean 4.36.0
and `lean -DwarningAsError=true Certificate.lean` for the scalar
implications only. Attainment of 16 is not claimed.
