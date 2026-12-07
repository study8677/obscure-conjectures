# Order 324, degrees 31/34: star cap of 20

Triangle bounds and common-neighbor counts exclude ordinary star high components of sizes 22 and 24. The spectral row remains open.

- [Proof](PROOF.md)
- [Python replay](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean arithmetic](lean/StarTwentyArithmetic.lean) and [axiom transcript](certificates/lean.txt)

Run `bash replay.sh` with Python 3 and Lean 4.36.0. The checks independently verify the finite size and incidence inequalities.
