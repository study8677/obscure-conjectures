# No diameter-circle digons at odd orders 445–451

This is a finite exclusion for the arrangement in [OEIS A359009](https://oeis.org/A359009). It excludes both bounded and unbounded digons at these 4 consecutive odd orders only. It does not determine the second-smallest odd order with a digon; in particular no claim is made here for odd orders 453 through 1153.

- [Proof and definitions](PROOF.md).
- Lean theorems: [445](lean/Order445Complete.lean), [447](lean/Order447Complete.lean), [449](lean/Order449Complete.lean), [451](lean/Order451Complete.lean).
- The Lean package reuses geometric and algebraic lemmas whose names include `1155`, but it does not import the order-1155 high root table, its checkpoint modules, or its exact-count proof. Each of the order-specific root and window certificates below is checked directly.
- The Lean checker selects interval multiplication endpoints from their signs. The ordering argument is proved in [QuickIntervals](lean/QuickIntervals.lean), and [QuarterGapCut](lean/QuarterGapCut.lean) proves that passing the optimized cut test excludes exactly the certified dropped ranges. For the shorter chord, the certified grid gap is at most two half-steps except at the short length nearest a quarter of the order, where it is at most three. The integer replayer uses independent interval arithmetic.
- The seed signs use certified [binary Gaussian-integer exponentiation](lean/FastRootPower.lean). This computes the same signs as the original linear recurrence.
- Run `python3 scripts/verify_lean.py` using Lean 4.36.0 (or specify its executable in `LEAN_BIN`). This verifies source fingerprints, rebuilds from an empty object directory with all warnings as errors, and recursively audits the project declarations for each theorem.
- Run `bash scripts/verify_certificates.sh` using Python 3 and GNU coreutils. The script verifies fingerprints and compares the JSON root parameters, interval boxes, windows and residual witnesses to the Lean literals. A separate integer implementation checks the root/phase enclosures and boundary inequalities for all 100,354 length pairs covering 22,530,593 normalized positions, then checks all 1,026 retained cases. It does not independently formalize the geometry or topology.
- The [optional generator](scripts/make_odd_window.py) searches for rational certificates. The replayer does not run the generator, trust any approximate sign, or search for replacement witnesses.

Independent Codex CLI adversarial review: **pending**. No Release or Zenodo update.
