# Six more one-complete-base mixed profiles excluded

[Proof](PROOF.md). In the order-325 degree-36/37 family
with one non-star complete bipartite base and at least
one cocktail-party component, the residual count drops
from 41 to 35. The full spectral row remains open.

Run `python3 scripts/check.py` in the umbrella repository
to reconstruct the prior residual profile set, recompute
the exact allowed pair/triangle data, and replay 116
rational certificate leaves. It does not recheck the
preceding 553 witnesses. In Lean 4.36.0,
`lean -DwarningAsError=true Certificate.lean` checks the
scalar split and count statements only.
