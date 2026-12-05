# First 703,901-basis rank-five partition closed

This closes cut 1, first pairing −5, for the remaining order-192 spectral case.
There are 703,901 generated bases. The projection cap excludes 8,491;
the [first short-dual pass](../2026-12-05-order-192-rank5-short-first)
excludes 633,590 and the [conditional pass](../2026-12-05-order-192-rank5-conditional-first)
excludes 47,145 more. The attached exact lattice-group frame certificates
exclude all remaining 14,675. Other generator partitions remain; this is not a
closure of the entire spectrum or the conjecture.

From a complete checkout run `bash replay.sh`. The replay regenerates the
partition, checks the initial cap ledger, recomputes and compares both dual
ledgers, reconstructs survivor indices and verifies every remaining basis with
rational equality- or neighborhood-frame certificates. It requires C++17,
Python 3, zstd, tar and sha256sum. The replay does not require SciPy or another
floating-point solver. Allow time and disk space for regenerating the full
retained stream.
