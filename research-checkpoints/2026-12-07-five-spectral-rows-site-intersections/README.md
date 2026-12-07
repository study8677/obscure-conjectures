# Root-site contrast bounds in five resistance-regular rows

For the five stated order-324/325 spectral rows, two ordinary base sites with effective degree at least ten at either site share at most one neighbor. Two degree-nine effective neighborhoods are either identical or meet at most once. This is a component restriction, not a spectral-row exclusion.

- [Proof](PROOF.md)
- [Exact Python enumeration](scripts/check.py) and [certificate](certificates/python.txt)
- [Independent Lean arithmetic](lean/FiveRowContrastArithmetic.lean) and [certificate](certificates/lean.txt)

Run `bash replay.sh` with Python 3 and Lean 4.36.0. The replays check the finite integer intervals; the graph and frame deductions are in the prose proof.
