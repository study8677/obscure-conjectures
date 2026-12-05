# Degree 29/30 at order 192: 50,000 more exact surviving-basis exclusions

This adds the zero-based interval [60,000,110,000) of the 300,141
retained Gram bases for the degree-29/30 spectrum, after running
the exact directional-cap filter on 491,672 generated cases.
Combined with the [previous checkpoint](../2026-12-05-order-192-degree29-first-batches),
90,000 retained bases now have exclusion certificates in the non-overlapping
intervals [0,20,000) and [40,000,110,000). The intervening gap and all
other ranges are not certified by these two packages. The full spectrum
is not yet excluded.

Run `bash replay.sh` from the full repository checkout. It checks
archive digests, regenerates the complete basis and cap ledger, and
independently replays all 50,000 new compact certificates. The retained
case positions and counts are part of the replay, which rejects OPEN.
The verifier needs Python 3, a C++17 compiler, zstd, tar and sha256sum;
no LP solver. The format and exact block-minimization argument are
documented in the previous checkpoint.
