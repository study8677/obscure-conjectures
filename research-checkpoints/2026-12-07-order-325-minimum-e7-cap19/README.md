# Order 325: minimum-cost E7 cap of 19

Parity, the classification of low projections and a multiplicity bound exclude E7 components of sizes 20 and 21 at minimum projection cost. This is not a full spectral-row exclusion.

- [Proof](PROOF.md)
- [Exact Python replay](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean arithmetic](lean/E7OmissionArithmetic.lean) and [certificate](certificates/lean.txt)

Run `bash replay.sh` with Python 3 and Lean 4.36.0. The Python replay checks the finite projection and parity-mask calculations; the Lean kernel checks the small multiplicity and scalar budget inequalities.
