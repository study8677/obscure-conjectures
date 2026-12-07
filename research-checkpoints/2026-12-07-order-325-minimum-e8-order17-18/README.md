# Order 325: minimum-cost E8 with 17 or 18 highs

[Proof](PROOF.md), C++ omission replay and exact Python projection
checker. Recompute both orbit transcripts and all projection tests
with:

    bash replay.sh
    lean -DwarningAsError=true Certificate.lean

The first stage uses a C++17 compiler and a Python-generated root
fixture. The Python second stage can instead check the supplied
orbit transcripts directly with `python3 scripts/check.py`. It checks
the representative ranks, ordinary coordinates, forced orientations,
parity and degree conditions, and trace arithmetic. Lean checks
rank/size accounting and the final trace arithmetic, reporting local
recursive axioms; it does not formalize the root enumeration.
No independent Codex approval is claimed.
