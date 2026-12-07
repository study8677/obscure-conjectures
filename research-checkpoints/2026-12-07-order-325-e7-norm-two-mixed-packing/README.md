# Order 325: norm-two E7 with 16 highs cannot coexist with the 40+28 pair

[Proof](PROOF.md). The first replay enumerates the E7 root choices and
all relevant bit projections. The second independently enumerates the
ordinary base profiles and computes their trace bounds. The Lean
certificate verifies arithmetic, not the graph proof.

    python3 scripts/e7_replay.py
    python3 scripts/ordinary.py
    lean -DwarningAsError=true Certificate.lean

This is a scoped exclusion in degree 36/37, not the complete row or
an independent Codex approval.
