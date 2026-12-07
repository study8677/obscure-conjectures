# Order 325: two additional impossible high-component packings

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate. In the 36/37 row the scoped 22+32+30 and
59+11+14 component combinations are excluded.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks all small omitted-edge profiles and all spanning-tree
bit projections, computes their multiplicity-weighted deficits,
and verifies the exact scalar bounds and packing sums. Lean checks
the numerical arithmetic with recursive axiom reports. The full
graph argument is not formalized and no independent Codex approval
is claimed.
