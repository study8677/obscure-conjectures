# AWGN orthoplex conjecture: the twenty-first diagonal

For each \(k\ge3\), let \(n=k+21\) and \(M=n+k\).
The optimized ordered soft energy converges to \(4k(k-1)\).
The paper's published error comparison (34) transfers the same limit
to normalized exact ML error. The Lean proof takes that comparison as
a premise, not as a newly verified communications theorem.

- [Original statement and provenance](SOURCE.md)
- [Human-readable proof](PROOF.md)
- [Lean entry point and reproducibility](VERIFICATION.md)
- [Independent Codex CLI review](codex_review.md)

From this directory, use Lean 4.36.0 and Python 3:

```sh
python3 scripts/verify_lean.py
sh scripts/replay_finite.sh
```

The first command compiles the exact pinned closure in an empty directory
and checks its declarations recursively. The second replays finite
fixtures and compares their outputs; it does not establish the limit.

Archive integrity negative controls:

```sh
python3 scripts/selftest_source_pack.py
```
