# Order 325: fixed-pair-dot Gram filtering

Partial progress on [Khan–Haidar, arXiv:2611.21670](https://arxiv.org/abs/2611.21670).
[Proof and scope](PROOF.md).

    python3 scripts/check.py

Run within a checkout of the progress branch. The standard-library
verifier replays earlier exact bounds, verifies each fixed-dot
exhaustion and reconstructs the stricter pair intervals before replaying
the new exact probes. It does not use an optimizer.
