# Cut one and first pairing zero: all 1,298,374 bases excluded

The [first four exact screens](../2026-12-05-order-192-rank5-c1-zero-screens)
leave 14,744 bases in this order-192 partition. The
[sign-class test](../2026-12-05-order-192-rank5-dual-sign-class)
excludes another 262. Each of the remaining 14,482 is excluded by
an exact rational lattice-group certificate. This checkpoint and
the five preceding numeric batches provide the full certificate
ledger without duplicating already published entries. This closes
this generator partition, not the whole order-192 spectrum.

Run `bash replay.sh` from a complete checkout. It regenerates
the basis cohort, reruns the screens, merges the published
certificates by original index and checks every surviving basis
without a numerical solver. Requires C++17, Python 3, zstd, tar,
sha256sum and standard shell tools.
