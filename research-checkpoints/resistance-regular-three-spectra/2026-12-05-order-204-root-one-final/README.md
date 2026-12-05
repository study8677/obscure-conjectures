# Order 204: the degree-14/15 root-one spectrum is impossible

For \(0^1,1^9,12^{59},17^{135}\), the
[equitable partition result](../2026-12-05-order-204-root-one-equitable/)
makes the high induced graph 11-regular. Its components force
at least 13 eigenvalues of \(2I+A_H\) above 5, but interlacing
allows only 10. See the [proof](PROOF.md).
Run `bash replay.sh` in a full checkout with C++17 and Python 3
to reproduce the exact root-slice and component certificates.

This excludes one spectrum. Order 204 still has its other
degree-21/22 rank-six candidate.
