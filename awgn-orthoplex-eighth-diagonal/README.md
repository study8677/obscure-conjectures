# AWGN orthoplex conjecture: eighth diagonal

For every integer $k\ge3$, put $n=k+8$ and $M=n+k$. This package establishes the ordered spherical exponential-energy limit $4k(k-1)$. Applying the exact-error transfer proved in the original paper gives $K^*_{n+k,n}=4k(k-1)$ on this diagonal of [Zlatanov's Conjecture 1](https://arxiv.org/html/2608.25805v1#S7.SS4). It does not prove the full conjecture.

**Independent Codex CLI review: pending.** No new release or DOI.

- [Mathematical proof and formal entry points](PROOF.md)
- [Source and statement crosswalk](SOURCE.md)
- [Reproducible checks and certificates](certificates/README.md)

```sh
python3 scripts/verify_lean.py
bash scripts/verify_fixtures.sh
sha256sum -c certificates/SHA256SUMS
```
