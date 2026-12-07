# Seven additional mixed star/cocktail-party packings excluded

[Proof](PROOF.md). In the order-325 degree-36/37 batch,
53 of the original 60 mixed profiles remain after this
conditional exclusion. This is not a whole-row result.

Run `python3 scripts/check.py` from this folder in the
umbrella repository. It regenerates the scalar profile list,
uses the published batch's witness keys to identify which
profiles remain, and checks the target-line budgets and
finite kernel arithmetic. It does not reverify the earlier
Farkas witnesses. Use `lean -DwarningAsError=true Certificate.lean`
with Lean 4.36.0 for the scalar checks only.
