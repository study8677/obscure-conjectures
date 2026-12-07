# Order 324, degrees 23/25: rank-16 cap of 63

This checkpoint excludes order 64 by a missing-column argument and an exact triangle replay. The spectral row is not excluded.

- [Proof](PROOF.md)
- [Python replay](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean replay](lean/RankSixteenPairArithmetic.lean) and [certificate](certificates/lean.txt)

Run `bash replay.sh` with Python 3 and pure Lean 4.36.0. Python and Lean `#eval` independently replay the numerical enumeration. Small inequalities are checked by the Lean kernel; the graph proof and the enumerated minima are not kernel-formalized.
