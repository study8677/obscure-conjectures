# Order 325: minimum-cost E8 with thirteen through fifteen highs

[Proof](PROOF.md), C++17 omission replay, exact rational Python
projection checker, and Lean arithmetic certificate.

    bash replay.sh
    lean -DwarningAsError=true Certificate.lean

The replay independently regenerates all three omission
transcripts, verifies ranks and ordinary coordinates for odd
orders, then enumerates the affine deficit projections and degree
filters for order fourteen. Python checks the resulting exact
trace values. Lean verifies numerical arithmetic with local
recursive axiom reports, not the full root search. No independent
Codex approval is claimed.
