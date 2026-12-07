# Order 325: 219 exact star/cocktail packing certificates

[Proof](PROOF.md), exact rational verifier, and Lean arithmetic
certificate. The witnesses exclude 219 of the 280 multisets
passing initial scalar tests in 36/37. With the separately
excluded pure cocktail case, 60 mixed multisets remain in
this particular packing family. The entire candidate spectra
are not excluded.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python constructs the inventory and the grouped low-projection
patterns and verifies all rational witnesses, without calling
an optimization solver. Lean checks the bookkeeping arithmetic
and reports every local recursive axiom dependency. It does not
formalize the entire projection enumeration. No independent
Codex approval is claimed.
