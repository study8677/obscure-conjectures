# Order 325: star-complement packing

Partial progress on [Khan–Haidar, arXiv:2611.21670](https://arxiv.org/abs/2611.21670).
[Proof and scope](PROOF.md).

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Run in a checkout of the progress branch. Python replays the earlier
exact frequency bounds and then checks the six finite packing
contradictions. Lean 4.36.0 checks the integer arithmetic lemmas and
the five interval contradictions, not the graph model.
