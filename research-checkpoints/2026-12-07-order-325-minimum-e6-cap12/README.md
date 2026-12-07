# Order 325: minimum-cost E6 components have at most 12 highs

The 16-high minimum-cost section is ruled out in both degree rows. The projection bits on its parity cube must be constants or single-coordinate selectors, and these cannot supply enough low neighbors. Neither complete spectral row is excluded.

- [Proof](PROOF.md)
- [Exact Python root and sign replay](scripts/check.py), [output](certificates/python.txt)
- [Lean arithmetic replay](lean/E6Full.lean), [output](certificates/lean.txt)
