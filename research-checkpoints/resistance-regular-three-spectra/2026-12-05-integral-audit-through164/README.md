# Order 162–164 exact exclusion

All 22 corrected integral candidates are excluded:
21 at order 162 and one at 164, with no arithmetic
candidate at order 163. [PROOF.md](PROOF.md) covers the
special signed case and the exact Gram certificate scope.

Run **bash replay.sh** in a full checkout with C++17,
Python 3.9+, zstd and standard shell tools. It regenerates
the complete arithmetic and basis rosters, verifies every
ledger, and rejects any open row.

Together with the [audit through 161](../2026-12-05-integral-audit-through161)
and the [quadratic-spectrum closure](../2026-12-05-rank-one-quadratic-closure),
this raises the consecutive lower bound to **165 vertices**.
The general existence question remains open.
