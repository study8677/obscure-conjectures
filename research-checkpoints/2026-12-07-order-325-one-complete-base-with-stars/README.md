# Complete bipartite component plus ordinary stars: only two overlays remain

[Proof](PROOF.md). In order 325, degree 36/37, consider
high packings made of one complete bipartite base with both
parts at least two, and otherwise only ordinary stars.
There are 69 packings after the initial filters. Sixty-six
have exact witnesses here; one was excluded in a separate
checkpoint, leaving just two overlays in this family.

Run `python3 scripts/check.py` to replay all 66 integer
separation certificates using rational arithmetic. It
does not require the solver used for witness discovery.
Run `lean -DwarningAsError=true Certificate.lean` with
Lean 4.36.0 for the scalar implications, not the graph
classification or a full-row proof.
