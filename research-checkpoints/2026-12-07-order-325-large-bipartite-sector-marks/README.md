# Order 325: sparse-mark bounds from both coordinate sectors

[Proof](PROOF.md), exact Python replay and Lean arithmetic certificate
for a uniform necessary component bound. These results are not whole
spectral exclusions.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python enumerates the full necessary integer interval for the
shared side constant, replays the minimum mark counts and trace
values on six examples, and labels the failing budgets. Lean checks
the same six minimum mark counts and the three highlighted trace
ratios by computation in the kernel, with recursive axiom reports.
The graph-frame argument is not formalized and no independent Codex
approval is claimed.
