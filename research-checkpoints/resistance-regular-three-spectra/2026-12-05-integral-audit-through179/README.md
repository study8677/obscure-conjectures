# Exact exclusion at orders 175–179

All 16 necessary integral spectra are excluded:
nine at 175, seven at 176 and none at 177–179.
[PROOF.md](PROOF.md) explains certificate coverage.
Run **bash replay.sh** with C++17, Python 3.9+, zstd and
standard shell tools to regenerate both rosters and
the basis streams, and to verify every integer witness.

Together with the [audit through 174](../2026-12-05-integral-audit-through174)
and the [quadratic closure](../2026-12-05-rank-one-quadratic-closure),
this supplies a consecutive lower bound of **180 vertices**.
The general existence question remains open.
