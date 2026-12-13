# AWGN orthoplex conjecture: twentieth diagonal

Scope: n=k+20, k≥3, and M=n+k, in Zlatanov's
[Conjecture 1](https://arxiv.org/html/2608.25805v1#S7.SS4).
Lean 4.36.0 source-exact verification passed. Independent Codex CLI review is pending; this is not in a Release or Zenodo archive.

- [Mathematical proof](PROOF.md): centroid bounds, finite activation,
  the lower and upper soft-energy bounds, and the transfer using the
  paper's Eq. (34).
- [Source and definitions](SOURCE.md): exact version, normalization,
  and the distinction between optimized soft energy and optimized ML error.
- [Formal source manifest](LEAN_SOURCES.sha256) and
  [paper-facing Lean root](lean/AWGNGeneralTwentiethComplete.lean).
  The pinned Lean development uses the explicit codimension dispatch;
  the readable proof uses a separate geometric argument.

## Reproduction

With Lean 4.36.0 installed through elan, run:

    python3 scripts/verify_lean.py --preflight-only
    python3 scripts/selftest_lean_driver.py
    python3 scripts/verify_lean.py
    sh scripts/verify_fixtures.sh

The preflight checks only source hashes and the import closure. The driver
self-test exercises small fixtures. The plain Lean command is the cold
build and recursive audit with warnings as errors; it uses no Mathlib.
The Python fixture checks are finite and described in [verification
notes](VERIFICATION.md). They do not substitute for a mathematical proof.

## Verified audit evidence

The [completed audit transcript](certificates/full-exact-lean-audit.log) and [source-bound certificate](certificates/full-exact-lean-audit.json) cover 8,460 pinned Lean modules and recursively audit 120,104 declarations. This was a source-exact, cache-accelerated run (2 fresh compilations in the final resumed run), not an independent cold build. The [review status](codex_review.md) is separate.
