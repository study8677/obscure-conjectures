# Order 325: three dense odd bipartite trace bounds

[Proof](PROOF.md), reproducible exact search, and Lean arithmetic
certificate. Full candidate spectra are not excluded here.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks every omitted-pair profile, the projected bit-vector
search and filtered positive deficits, bounds their multiplicities,
and asserts the exact final values for all six profiles. The
[replay log](certificates/python.txt) gives detailed counts. Lean
certifies the arithmetic of the weakest profile in each row,
with recursive axiom reports for every local declaration; it does
not formalize the graph enumeration. No independent Codex approval
is claimed.
