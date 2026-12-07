# Two complete bipartite bases plus ordinary stars: 154 exclusions

[Proof](PROOF.md). In the order-325 degree-36/37 row, there
is only one residual overlay among this family of 155:
two K2,8 bases plus four 13-edge stars. The checker
replays 154 exact witnesses using standard-library rational
arithmetic. It does not assert that the residual overlay occurs.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Use Lean 4.36.0 for the scalar checks only. This is not
a full-row graph proof or an independent Codex approval.
