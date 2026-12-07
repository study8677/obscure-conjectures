# Order 325: common-high incidence checkpoint

Partial result for [Khan–Haidar, arXiv:2611.21670](https://arxiv.org/abs/2611.21670).
See [proof and scope](PROOF.md).

    python3 scripts/check.py
    python3 scripts/check_pair_ranges.py
    lean -DwarningAsError=true Certificate.lean

Run in this directory within the progress branch checkout. Python uses
only the standard library. It reads previous checkpoints for candidate
bookkeeping, recomputes the constraints and validates the 195 nodes of the
five JSON certificates. The pair-range replay separately compares
6,243 type pairs against uncompressed exact sets. Lean 4.36.0 verifies the stated elementary divisibility
and interval lemmas, not the full graph model or the tree.
