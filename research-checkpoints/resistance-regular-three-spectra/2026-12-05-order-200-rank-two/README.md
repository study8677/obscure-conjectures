# Order 200: the final rank-two spectrum excluded

Suppose degrees are 27 and 28 and the Laplacian spectrum is
\(0^1,6^2,20^{51},30^{146}\). The degree trace gives 188 low
and 12 high vertices. The Gram matrix
\(B=(L-20I)(L-30I)-3J=336E_6\) has squared norms 3 and 9.
Its row sums vanish, and the rank-two frame operator is 336I.
The common-neighbor formula gives product floors -7, -8,
and -9 for low-low, mixed, and high-high pairs, respectively.

The volume-sampling weight of bases with some high vertex is at
most the expected number of high vertices, \(108/336\).
Thus the all-low basis weight is at least \(336(336-108)\);
divide by \(\binom{188}{2}\) and round up for determinant
cutoff 5. Select a maximum-determinant all-low basis.
The [Gram enumeration argument](../2026-12-05-order-198-rank-six-canonical/)
and the exact determinant and codeword checks cover its two
possible retained rows, given in `certificates/BASES.txt`.
The separate integer capped-projection verifier excludes
both from the supplied two witnesses. Run `bash replay.sh`
with C++17 and standard shell tools.

This excludes only that spectrum, not order 200.
