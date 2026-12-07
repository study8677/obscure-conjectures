# Order 325: ordinary nonbipartite rank 12 excluded

The [component proof](PROOF.md) rules out this type in both 32/33
and 36/37. Whole spectral rows remain open; this is a research checkpoint,
not a theorem about the complete conjecture.

Run from this directory with Python 3.10+ and Lean 4.36.0:

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

The standard-library Python replay checks the 12-by-12 matrix inverse,
computes the exact projected inner-product table for all 495 four-sets
relative to a fixed four-set (sufficient by site relabeling), independently
enumerates feasible local integral mark patterns at a fixed negative
site using the necessary incident-edge conditions, and matches the
arithmetic and local outputs in [certificate.json](certificate.json).

[Certificate.lean](Certificate.lean) verifies the pair constants,
the lower and upper numerical deductions, and their incompatibility,
with recursive axiom reports for all four declarations. The graph
frame and geometric implications are supplied by the written proof;
these are not formalized here. No independent Codex approval is claimed.
