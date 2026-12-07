# Order 325 (36/37): an even 24+30+30 four-hub packing is impossible

[Proof](PROOF.md). Run `python3 scripts/check.py` to enumerate the
bases and projections and replay the exact trace bounds. Run
`lean -DwarningAsError=true Certificate.lean` on Lean 4.36.0 for
the trace conversion and packing arithmetic only. This scoped
result neither resolves the row nor claims Codex approval.
