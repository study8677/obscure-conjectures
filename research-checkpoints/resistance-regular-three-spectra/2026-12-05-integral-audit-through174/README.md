# Exact exclusion at orders 165–174

All 21 necessary integral spectra are excluded. The main
rank-five case regenerates and independently checks
2,195,642 Gram basis rows in ten disjoint bands.
See [PROOF.md](PROOF.md) for the determinant, neighbor and
coverage arguments, and CASES.tsv for every roster row.

Run **bash replay.sh** from a full checkout with C++17,
Python 3.9+, zstd and standard shell tools. The large Gram
bands stream directly through the certificate checker
rather than being saved as multi-gigabyte inputs. The
script recomputes hashes, checks the complete ledgers,
and replays all exact tails without a numerical solver.

Together with the [audit through 164](../2026-12-05-integral-audit-through164)
and the [quadratic-spectrum closure](../2026-12-05-rank-one-quadratic-closure),
the consecutive lower bound is **175 vertices**. The general
existence question remains open.
