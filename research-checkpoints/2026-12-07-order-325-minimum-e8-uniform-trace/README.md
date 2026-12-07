# Order 325: uniform trace bound for minimum-cost E8

[Proof](PROOF.md), independent C++17 and Python exact replay,
and Lean arithmetic certificate. The new computed sizes are ten
and twelve highs; the other sizes are linked.

    bash replay.sh
    lean -DwarningAsError=true Certificate.lean

The exact replay checks the two omission-orbit transcripts and
the ranks, affine deficits, central-unit obstruction inputs,
and forced-orientation degree filters. Lean reports axiom
dependencies of the scalar trace and size arithmetic. It does
not formalize the graph geometry. No independent Codex approval
is claimed.
