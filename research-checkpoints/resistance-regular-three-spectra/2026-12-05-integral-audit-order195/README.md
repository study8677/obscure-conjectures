# Order 195 completely excluded

The nine integral cases at order 195 are excluded by the
[proof and certificates](PROOF.md). The replay regenerates
both exact arithmetic rosters, compares the rank-screen
ledgers, and checks the remaining Gram and clique witnesses.
Run **bash replay.sh** in a full checkout with C++17,
Python 3.9+ and the standard shell tools.

Combined with the [audit through 194](../2026-12-05-integral-audit-through194)
and the [quadratic-spectrum closure](../2026-12-05-rank-one-quadratic-closure),
the consecutive lower bound is **196 vertices**. The general
existence question remains open.
