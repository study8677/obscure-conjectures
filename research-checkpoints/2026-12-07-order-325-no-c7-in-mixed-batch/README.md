# All remaining C7 cases in the mixed star/cocktail-party batch are excluded

[Proof](PROOF.md). Ten mixed profiles containing C7 remained after the
previous checkpoint; none can occur. The mixed batch drops from 53 to 43.
This does not resolve the other component families or the spectral row.

Run `python3 scripts/check.py` in the umbrella repository. It reconstructs
the batch from the published Farkas witness keys, verifies the seven-bit
label bound, and checks the star-label and owner-mark arithmetic. It
does not reverify the earlier witnesses or formalize the graph proof.
The scalar Lean file builds with Lean 4.36.0 using
`lean -DwarningAsError=true Certificate.lean`.
