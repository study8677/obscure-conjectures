# Order 325: a size cap for E8 at squared common norm four

[Proof](PROOF.md). 33 highs are impossible in this component
class; the proved cap is 26. The exact Python script verifies
the lattice orbit, negative-dot graph and character spectrum.
Lean 4.36.0 checks the scalar spectral arithmetic only.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

This certificate does not establish that 26 is attainable.
