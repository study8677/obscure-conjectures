# Order 325: two-star occupancy and C₅ signs

[Proof and scope](PROOF.md).

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Run within a checkout of the progress branch. Python replays the earlier
count bounds, verifies the type signatures and tests the exact dot cases.
Lean 4.36.0 checks the arithmetic, not the whole graph model.
