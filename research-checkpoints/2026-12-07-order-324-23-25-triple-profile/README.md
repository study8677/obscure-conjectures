# Order 324, degrees 23/25: one nonbipartite component profile excluded

This checkpoint excludes the simultaneous presence of two rank-15 and one rank-16 ordinary nonbipartite high components. It also tightens the rank-16 order bound to 72+p for 1≤p≤4 positive modes. It does not exclude the entire Laplacian spectrum or resolve the conjecture.

- [Proof](PROOF.md)
- [Independent finite arithmetic replay](scripts/check.py) and [its certificate](certificates/python.txt)
- [Pure Lean 4 arithmetic checks](lean/TripleProfileArithmetic.lean) and [their axiom transcript](certificates/lean.txt)

Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. The two checkers cover the finite numerical bounds and profile packing used in the proof. The structural graph and inertia arguments are given in the prose proof, not formalized here.
