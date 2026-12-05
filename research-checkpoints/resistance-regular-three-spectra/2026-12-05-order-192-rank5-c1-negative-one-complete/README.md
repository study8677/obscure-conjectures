# Cut one and first pairing −1: all 2,517,937 bases excluded

The [five exact screening passes](../2026-12-05-order-192-rank5-c1-negative-one-screens)
left 28,303 of the 2,517,937 bases in the last order-192 spectrum's
partition with one low basis row and first pairing −1. Every
one of these survivors is excluded by an independently checked
exact rational lattice-group certificate. The attached records
and the earlier six numeric batches complete the partition
without duplicating their certificate entries. This is not an
exclusion of the whole last spectrum.

Run `bash replay.sh` from a complete checkout. It regenerates
all bases, checks every screening ledger, joins the exact
certificate batches by original generator index and checks the
remaining 28,303. Requires C++17, Python 3, zstd, sha256sum and
ordinary shell tools. No numerical solver is needed for replay.
