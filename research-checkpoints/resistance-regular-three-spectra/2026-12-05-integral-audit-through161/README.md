# Exact exclusion at orders 160–161

Both corrected integral searches give 25 necessary spectra
at order 160 and none at 161. Every case is excluded by the
[analytic and exact certificate proofs](PROOF.md). Five
multiplicity patterns share the [axial proof](AXIAL.md).

Run **bash replay.sh** from a full checkout with C++17,
Python 3.9+ and SymPy, zstd, and standard shell tools.
It regenerates the arithmetic and Gram catalogues and checks
the exact archive with no numerical solver. With the
[earlier audit](../2026-12-05-integral-audit-through159)
and [quadratic closure](../2026-12-05-rank-one-quadratic-closure),
the consecutive lower bound is **162 vertices**. No claim
is made about existence at that order.
