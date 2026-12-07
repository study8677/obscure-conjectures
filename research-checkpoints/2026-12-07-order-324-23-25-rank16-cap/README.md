# Order 324, degrees 23/25: stronger rank-16 component cap

An ordinary nonbipartite rank-16 component has at most 68 high vertices, improving the earlier bound 80 without any mode-count assumption. This excludes high-order components, not the entire candidate spectrum.

- [Proof](PROOF.md)
- [Python arithmetic replay](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean arithmetic replay](lean/RankSixteenHalfArithmetic.lean) and [axiom transcript](certificates/lean.txt)

Run `bash replay.sh` with Python 3 and pure Lean 4.36.0. Both check the finite arithmetic used in the proof; the geometric and Gram arguments are given in prose.
