# Order 324, degree 42/43: rank-five spectral row excluded

This is an independent computational replay and an alternative exact search, not the first exclusion of this spectral row. An [earlier proof in this branch](../2026-12-07-order-324-42-43-rank-five-closed/PROOF.md) already excludes the same row by a different argument. Do not count this as an additional eliminated row in the global ledger.

The final complete \(K_{5,23}\) host at weighted level 14 cannot be realized. The column-ordered exact search returns no candidates across 34 clique-size partitions. Together with the preceding exclusions, this removes the **degree-42/43 rank-five spectral row**, not every order-324 row and not the overall resistance-regular graph conjecture.

From the repository root, using Python 3 and g++ (the latter for the preceding larger-side-25 replay):

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-42-43-rank-five-row-closed/scripts/check.py

[Proof and coverage](PROOF.md) · [Census and replay output](certificates/). This research checkpoint does not claim whole-project Lean formalization or independent Codex review.
