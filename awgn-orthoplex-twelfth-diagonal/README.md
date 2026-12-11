# AWGN orthoplex conjecture: twelfth diagonal

For every integer $k\ge3$, put $n=k+12$ and $M=n+k$. The infimum of the ordered spherical exponential energy tends to $4k(k-1)$. With the published exact-error transfer, this gives $K^*_{n+k,n}=4k(k-1)$ on this diagonal of [Zlatanov's Conjecture 1](https://arxiv.org/html/2608.25805v1#S7.SS4), not on every remaining diagonal.

**Independent Codex CLI review pending.** No new release or DOI.

- [Proof and Lean entry points](PROOF.md)
- [Source and statement crosswalk](SOURCE.md)
- [What the reproducible exact checks cover](certificates/README.md)

```sh
python3 scripts/verify_lean.py
bash scripts/verify_fixtures.sh
```
