# Order 325: anchored residual Gram checkpoint

Partial progress on [Khan–Haidar, arXiv:2611.21670](https://arxiv.org/abs/2611.21670).
[Proof and scope](PROOF.md).

    python3 scripts/check.py

Run within a checkout of the progress branch. The standard-library script
replays the previous type-presence and triple certificates, checks the
anchored exact-rational matrix searches, and verifies the final branch
certificates. No optimizer or floating-point arithmetic is used in replay.
