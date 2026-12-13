# AWGN orthoplex conjecture: seventeenth diagonal

For every integer $k\ge3$, at $n=k+17$ and $M=n+k$, the optimum ordered
spherical exponential energy tends to $4k(k-1)$. The exact normalized ML
error corollary invokes the paper's published transfer estimate (34).
This is one diagonal, not a solution for all $3\le k\le n-1$.

- [Mathematical proof](PROOF.md)
- [Original conjecture and scope](SOURCE.md)
- [Lean theorem](lean/AWGNGeneralSeventeenthComplete.lean)
- [Verification and replay](VERIFICATION.md)
- [Independent review status](REVIEW_STATUS.md)

With the pinned Lean version, run `python3 scripts/verify_lean.py` for
standalone compilation from source and the recursive axiom audit. Use
`JOBS=2` on memory-constrained machines. Source compilation can take
substantial time. Fast independent arithmetic checks are separate:
`bash scripts/verify_fixtures.sh`. Their scope is listed in
[the certificate guide](certificates/README.md).

To inspect all Lean sources without compiling, run
`python3 scripts/unpack_sources.py path-to-an-empty-directory`.
The archive and visible source copies are hash-checked. No Mathlib or
precompiled package objects are required.
