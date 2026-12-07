# Order 325: odd minimum-cost E8 sections

[Proof](PROOF.md), independent C++ and Python exact replay, and Lean
arithmetic certificate. The new exact cases are nine and eleven
highs and are combined with linked results for the other odd sizes.

    bash replay.sh
    lean -DwarningAsError=true Certificate.lean

The replay regenerates the omission orbits and verifies the four
representatives' induced degrees and rank. Lean checks numerical
orbit and exhaustiveness arithmetic with recursive axiom reports.
The structural root calculation is not formalized here and no
independent Codex approval is claimed.
