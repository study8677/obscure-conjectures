# Order 325: trace cost for petal-rich high components

[Proof](PROOF.md), exact arithmetic replay and Lean arithmetic
certificate. It gives a trace charge when the number of petals
is at least the size of the owner side.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the numerical constants and independently tests
the algebraic simplification across finite ranges of a,b,k.
Lean checks the symbolic affine simplification and the two
rational outputs, reporting local recursive axioms. The
frame argument is not formalized here and no independent
Codex approval is claimed.
