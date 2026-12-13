# First odd digons in Shannon's diameter-circle arrangement

For odd orders 3 through 233, the arrangement has no digon. At order
235 it has exactly 470 digons, all bounded. See [the proof](PROOF.md)
and the [formal model conventions](LEAN_MODEL.md). The count does not
exclude the unbounded chamber by definition.
The original counterexample at 235 is due to
[an earlier contribution by shubhamphal](https://github.com/lefttosolve2/open-math-agents/pull/225166).
This entry is about the minimal odd order and the exact count.

Independent Codex review is pending unless a bound `codex_review.md`
is present. A verified main-branch result is not a Release or a Zenodo
deposit, and no independent approval is implied by the Lean or arithmetic
checks.

From the project directory:

- `bash scripts/verify-exact.sh` regenerates the independent exact
  arithmetic census for odd orders 3 through 235, verifies the
  exceptional caps, and tests rejection of malformed replay inputs.
  It needs Python 3, Node.js and g++ with 128-bit
  integers. It does not run Lean.
- `bash scripts/verify-lean.sh lean scripts/build-resumable.py` builds the
  entire standalone Lean 4.36.0 proof from source and runs the recursive
  axiom audit. Requires the pinned Lean toolchain and Python 3; no Mathlib
  or precompiled package files. A clean numerical replay is substantial.
  Set `LEAN_JOBS` to a suitable number of workers for the available memory.
- `bash scripts/verify-readonly-audit.sh lean <checked-object-directory>`
  can re-elaborate headline roots and audit dependencies without writing.
  It requires already checked objects. It is not a substitute for a
  cold build and does not bundle any objects.
- `python3 -B scripts/verify-seal.py --with-review-history .` checks
  the complete source/certificate inventory and SHA-256. A separate
  review history, if present, is checked for its binding to the seal.
  This is not a mathematical verifier or a substitute for reading the
  review evidence.

The unconditional headline theorem is
`A359009.first_odd_order_and_count` in
[`A359009Closed.lean`](lean/A359009Closed.lean). The fact that all the
235-order digons are bounded is checked by
[`UnrestrictedFaces235.lean`](lean/UnrestrictedFaces235.lean).
