# Exact closure through order 197

All ten integral spectra at 196 are excluded, and order
197 has no integral candidate in either corrected enumerator.
[PROOF.md](PROOF.md) explains the analytic and rank-four
exclusions, including all 131,579 generated bases.

Run **bash replay.sh** with C++17, Python 3.9+, zstd and
standard shell tools. It compares both exact arithmetic
rosters, recomputes the inherited rank screens and streams
the full basis lists through the integer certificate
checker. No numerical optimizer is invoked.

Together with the [order-195 audit](../2026-12-05-integral-audit-order195)
and the [quadratic-spectrum closure](../2026-12-05-rank-one-quadratic-closure),
this gives a consecutive lower bound of **198 vertices**.
The general existence question remains open.
