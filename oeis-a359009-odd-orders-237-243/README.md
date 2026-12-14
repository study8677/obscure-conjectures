# No diameter-circle digons at orders 237, 239, 241, and 243

This is a finite exclusion for the arrangement in [OEIS A359009](https://oeis.org/A359009). It excludes both bounded and unbounded digons at these four odd orders only. It does not determine the second-smallest odd order with a digon; in particular no claim is made here for odd orders 245 through 1153.

- [Proof and definitions](PROOF.md).
- Lean theorems: [237](lean/Order237Complete.lean), [239](lean/Order239Complete.lean), [241](lean/Order241Complete.lean), [243](lean/Order243Complete.lean).
- The Lean package reuses geometric and algebraic lemmas whose names include `1155`, but it does not import the order-1155 high root table, its checkpoint modules, or its exact-count proof. Each of the four root and window certificates below is checked directly.
- Run `python3 scripts/verify_lean.py` using Lean 4.36.0 (or specify its executable in `LEAN_BIN`). This verifies source fingerprints, rebuilds from an empty object directory with all warnings as errors, and recursively audits the project declarations for each theorem.
- Run `bash scripts/verify_certificates.sh` using Python 3 and GNU coreutils. The script verifies fingerprints and compares the JSON root parameters, interval boxes, windows and residual witnesses to the Lean literals. A separate integer implementation checks the root/phase enclosures and boundary inequalities for all 28,802 length pairs covering 3,471,241 normalized positions, then checks all 618 retained cases. It does not independently formalize the geometry or topology.
- The [optional generator](scripts/make_odd_window.py) searches for rational certificates. The replayer does not run the generator, trust any approximate sign, or search for replacement witnesses.

Independent Codex CLI adversarial review: **pending**. No Release or Zenodo update.
