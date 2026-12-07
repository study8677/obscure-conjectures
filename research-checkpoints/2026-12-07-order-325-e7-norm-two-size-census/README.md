# Order 325 (36/37): size and trace bounds for the norm-two E7 section

[Proof](PROOF.md). Run `python3 scripts/check.py` with Python 3.10+
and a C++20-capable `g++` on PATH. Python builds the root fixture,
compiles the standalone census in a temporary directory, rechecks
each retained mask, and checks every rank and trace comparison
with exact rational arithmetic. Run
`lean -DwarningAsError=true Certificate.lean` with Lean 4.36.0
to replay the scalar arithmetic only. These are necessary
conditions for one component class, not a full row exclusion.
