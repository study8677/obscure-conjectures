# AWGN Conjecture 1: the full intermediate orthoplex range

For every fixed \(n\ge4\) and \(3\le k\le n-1\), the optimal
ordered spherical exponential energy on \(M=n+k\) sites tends to
\(4k(k-1)\). The original paper's already-published Eq. (34)
transfers this limit to normalized exact ML error, and Eq. (35)
identifies it with the leading coefficient in Conjecture 1.
The Lean transfer explicitly takes Eq. (34) as a premise.

- [Primary source and exact claim](SOURCE.md)
- [Mathematical proof](PROOF.md)
- [Lean verification and finite fixtures](VERIFICATION.md)
- [Independent-review status](codex_review.md)

```sh
python3 scripts/verify_lean.py
sh scripts/replay_finite.sh
```
