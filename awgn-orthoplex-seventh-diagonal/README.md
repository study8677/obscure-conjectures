# AWGN orthoplex conjecture: seventh diagonal

For every integer $k\ge3$, on the whole diagonal $n=k+7$ of [Zlatanov's Conjecture 1](https://arxiv.org/html/2608.25805v1#S7.SS4), the optimal high-SNR leading coefficient is $K^*_{n+k,n}=4k(k-1)$. The unconditional result here is the two-sided limit for the ordered spherical exponential energy. The exact maximum-likelihood statement uses Corollary 2, Eq. (34) of the paper as an explicit input. No claim is made for $n-k\ge8$.

**Review status: pending independent Codex CLI review.** This is not a release or a new DOI.

- [Mathematical proof and Lean entry points](PROOF.md)
- [Statement and source crosswalk](SOURCE.md)
- [Reproducibility and certificates](certificates/README.md)

Run from this directory with Lean 4.36.0 and Python 3:

```sh
python3 scripts/verify_lean.py
bash scripts/verify_fixtures.sh
sha256sum -c certificates/SHA256SUMS
```

The Lean build uses a fresh directory, not cached project artifacts. It requires neither Mathlib nor external packages. The Python fixtures test stated finite instances and do not claim to establish the universal limit.
