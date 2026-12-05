# Boundary repair and consecutive audit through order 194

See [the proof](PROOF.md) for how this checkpoint reconnects
previous finite case closures after the quadratic-projector
sign correction. The conservative corrected integer roster
for orders 180–194 is exactly the 95 historical integer
candidates at 180–192, with no integer candidate at 193 or
194. Every revised quadratic candidate through 194 is checked
against the exact exclusion ledger.

Run **bash replay.sh** from a full checkout with C++17, Python
3.9+ and standard shell utilities. It independently rebuilds
the historical and corrected rosters and rechecks the quadratic
exclusions. The prior integral graph certificates are in the
three linked checkpoints in PROOF.md; this bridge checks their
arithmetic coverage, not each historical graph certificate
again.

The consecutive lower bound is now **195 vertices** for the
three-positive-eigenvalue question. This does not assert existence
at order 195 or solve the question at arbitrary order.
