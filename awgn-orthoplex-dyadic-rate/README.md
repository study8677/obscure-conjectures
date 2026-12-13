# AWGN orthoplex codes: a one-sided finite-SNR upper rate

A quantitative supplement to the [full intermediate-range proof](../awgn-orthoplex-intermediate-conjecture/README.md), not a second solution of Conjecture 1. For fixed dimension and code size, the excess over the limiting soft-energy value is at most order \((\log s)^2/s\) from above, where \(s=n\gamma/4\). The result does **not** give a lower convergence rate or an absolute-error bound.

- [Theorem and self-contained proof](PROOF.md)
- [Original source and scope](SOURCE.md)
- [Reproduction and certificates](VERIFICATION.md)
- [Independent review status](codex_review.md)

Run from this directory with Lean 4.36.0 and Python 3:

    python3 scripts/verify_lean.py
    python3 scripts/check_formal_dyadic_upper.py

The first command rebuilds the exact pinned source closure from an empty output directory and recursively checks its axioms. The second checks finite rational fixtures only. The normalized exact ML error follows using the paper's already-proved comparison (34), taken as a premise by Lean.
