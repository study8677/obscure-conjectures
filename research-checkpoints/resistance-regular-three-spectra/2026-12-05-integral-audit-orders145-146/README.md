# Isolated exclusions at orders 145–146

Both corrected integral enumerators find just one necessary
spectrum: order 145, degrees 26/27, roots 5, 20 and 29, with
multiplicities 3, 26 and 115. It is excluded by the
[high-basis frame argument](../2026-12-05-integral-audit-through135/PROOF.md).
Its integer projector has scale 360, low/high squared norms
4 and 9, and 45 low vertices. The low trace is (180<360),
so high vertices provide a basis. The directions in the
certificate exclude all 198 candidates surviving the square-class screen
(197 empty, one exact moment interval contradiction).

Run `bash replay.sh` to re-enumerate the spectra with C++17
and recompute the exact rank-three ledger in Python.
The [quadratic cases](../2026-12-05-rank-one-quadratic-closure)
are already excluded. Order 144 remains open, so these two
isolated exclusions do not raise the consecutive lower bound.
