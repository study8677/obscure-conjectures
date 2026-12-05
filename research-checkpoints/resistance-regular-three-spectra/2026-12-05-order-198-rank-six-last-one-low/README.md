# Order 198 excluded: final one-low rank-six bases

The last candidate spectrum has degrees 15/16 and positive Laplacian
roots 3, 11, 18. This checkpoint covers all one-low bases with first
product -1 or 0. Across the 25 prefixes the corrected generator
produces **5,006,651 bases**. Capped projection leaves **3,188**,
all excluded by exact frame or neighborhood certificates. No basis
survives. The [proof](PROOF.md) explains completeness of the rank-six
cover and the certificate conditions. Run `bash replay.sh` in a full
checkout with C++17, Python 3, zstd and standard shell tools. Set
`JOBS` to control parallel replay; there is no numerical solver in
the verifier.

Together with the prior rank-six checkpoints and the exclusions of
[13 low-rank](../2026-12-05-order-198-low-rank/),
[one rank-four](../2026-12-05-order-198-rank-four/), and
[one rank-seven](../2026-12-05-order-198-rank-seven-closed/) spectrum,
all 16 integral spectra at order 198 are impossible. The
[quadratic closure](../2026-12-05-rank-one-quadratic-closure/) also
covers order 198. With the previously verified obstruction through
197, a connected nonregular resistance-regular graph with exactly
three distinct positive Laplacian eigenvalues, if one exists,
must have at least 199 vertices. The separate
[order-199 exclusion](../2026-12-05-orders-199-203-arithmetic/)
then raises the consecutive lower bound to **200 vertices**.

This is a finite checkpoint, not a solution of the general question,
and does not assert Lean formalization or publication review.
