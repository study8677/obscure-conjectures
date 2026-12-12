# OEIS A280940 = A384225: subparts and 2-dense divisor blocks

For every positive integer n, the k-th positive-width part of the
symmetric representation of sigma(n) contains exactly as many
unit-width subparts as there are odd divisors in the k-th maximal
2-dense divisor block. The order is left to right on both sides.
Thus the full irregular rows coincide, not just their row sums.

- [Mathematical proof and provenance](PROOF.md)
- [Final Lean theorem: `DivisorFold.oeis_rowwise`](Pulse.lean)
- [Axiom audit](certificates/lean-audit.txt) and [independent replay](certificates/replay.txt)
- [Independent review status](codex_review.md)

Run `bash scripts/check.sh` with the pinned Lean 4.36.0 toolchain
(or set `LEAN_BIN` to its exact executable). This cold-compiles four
source modules with warnings as errors and recursively checks every
source declaration. Run `python3 scripts/replay.py` for the separate
numerical replay, which verifies 200,000 divisor/folded-event rows and
15,000 rows also from the raw periodic A237048 definition.

Main-branch pre-release; not part of the published v1.3.0 release
and not independently approved yet.
