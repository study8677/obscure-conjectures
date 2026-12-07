# The last two complete-bipartite-plus-stars overlays are excluded

[Proof](PROOF.md). This finishes the restricted order-325 degree-36/37
family in which there is exactly one complete bipartite base with
both parts at least two, and all other high components come from
ordinary stars. Other families and the full spectral row are open.

Run `python3 scripts/check.py` to regenerate the two profile type
lists, pair and degree tests, and verify all 21 exact leaves. This
does not recheck the earlier 66 exclusion certificates. Use
`lean -DwarningAsError=true Certificate.lean` in Lean 4.36.0
for the scalar implications only.
