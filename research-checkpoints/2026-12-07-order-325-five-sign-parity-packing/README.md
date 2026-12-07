# Order 325: C₅ parity packing exclusion

Partial result for [Khan–Haidar, arXiv:2611.21670](https://arxiv.org/abs/2611.21670).
The [proof](PROOF.md) bounds a required type by 48 despite the
previously certified lower bound 62.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Run inside a checkout of the progress branch. Python replays the
earlier exact counts, checks the type signatures and the packing
arithmetic. Lean 4.36.0 checks integer arithmetic in the inequalities,
not the graph model.
