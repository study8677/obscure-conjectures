# Order 325: cap of 21 for minimum-cost E7 components

A finite classification of low projections on the 27-root section, followed by a frame contrast, excludes every component of this type with 22 or more highs. Neither complete spectral row is excluded.

- [Proof](PROOF.md)
- [Exact Python replay](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean arithmetic](lean/E7SectionArithmetic.lean) and [certificate](certificates/lean.txt)

Run `bash replay.sh` using Python 3 and Lean 4.36.0. The Python replay covers the root, basis and integer/rational classification; the Lean kernel checks the small arithmetic bounds used by the proof.
