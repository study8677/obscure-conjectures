# Order 324, degrees 23/25: rank-16 cap of 66

Counting high–low triangles excludes the remaining component orders 67 and 68. This is an unconditional bound for ordinary nonbipartite rank-16 high components in the specified spectral row, not an exclusion of the row.

- [Proof](PROOF.md)
- [Python arithmetic replay](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean arithmetic replay](lean/RankSixteenTriangleArithmetic.lean) and [axiom transcript](certificates/lean.txt)

Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. The checkers cover the finite wedge and slot arithmetic; the graph arguments are in the proof.
