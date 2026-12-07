# Complete 45-high component with three 13-high stars excluded

[Proof](PROOF.md). The order-325 degree-36/37 packing consisting of a
complete K5,9 base and three 13-edge stars is impossible. This rules out
one packing, not the remaining spectral row.

Run `python3 scripts/check.py` to reproduce the rational type list,
the admissible neighbor-type check and the separation arithmetic.
Run `lean -DwarningAsError=true Certificate.lean` in Lean 4.36.0
for scalar inequalities only. The full graph reasoning is in the proof.
