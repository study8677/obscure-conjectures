# Order 324, degrees 31/34: degree cap of 18 on small even sides

The projection of a dense low onto a 20-high clique constrains its dot with an outside connector. This excludes degree 20 on even sides of size two through seven in ordinary bipartite bases.

- [Proof](PROOF.md)
- [Python arithmetic](scripts/check.py) and [certificate](certificates/python.txt)
- [Lean arithmetic](lean/ConnectorEighteenArithmetic.lean) and [axiom transcript](certificates/lean.txt)

Run `bash replay.sh` using Python 3 and Lean 4.36.0. This checks the finite arithmetic in the proof, not the whole spectral row.
