# Order 325: trace cost of minimum-cost E8 sections with 24 highs

The [proof](PROOF.md) gives positive fractional middle-trace bounds
in both candidate rows. It also recognizes ordinary line-graph
coordinates in every admissible orientation with a noncentral deficit.
No whole spectral row is excluded by this checkpoint.

From this directory, using Python 3.10+ and Lean 4.36.0:

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

The Python checker uses exact rational arithmetic. It replays the
four-omission orbit, the affine enumeration of trace-deficit projections,
parity and minimum degree of their forced orientations, orthonormality
and ordinary-coordinate tests, and the numerical trace formulas. It
compares the outcome to [certificate.json](certificate.json).
Lean certifies the arithmetic deficit bounds and the exact trace
values, and reports recursive axioms for every local declaration.
The root enumeration and frame arguments are not formalized in Lean.
No independent Codex approval is claimed.
