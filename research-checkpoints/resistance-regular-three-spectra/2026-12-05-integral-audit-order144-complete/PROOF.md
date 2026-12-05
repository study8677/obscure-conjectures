# Complete coverage at order 144

The two conservative corrected integral enumerators agree on
17 spectra. The previous rank-one, rank-two, coupled and
zero-support checks reduce this list to the six listed degree
pair entries in FINAL_INPUTS.txt. The degree pairs 11/14 and
33/34 are excluded in the [zero-support rank-two proof](../2026-12-05-order-144-rank-two-zero/PROOF.md);
55/58 in the [signed rank-one proof](../2026-12-05-order-144-rank-one-signed/PROOF.md);
21/22 and 23/24 in the [rank-three/four replay](../2026-12-05-order-144-rank-three-four/).
Only the degree-15/16 rank-five frame remains.

## Rank-five coverage

In the [first rank-five proof](../2026-12-05-order-144-rank-five-first-slice/PROOF.md),
a selected maximum-volume basis has zero or one low rows and
integer Gram determinant at least 1389. High profiles occur
at least five times, and every vertex has odd cross-degree.
With an indexing of the selected basis compatible with the
generator, the first pair product is odd and belongs to
\(-7,-5,-3,-1,1,3,5,7,9,11\) when there is no low row, and
\(-5,-3,-1,1,3,5,7,9\) when there is one low row.
The [product floor](../2026-12-05-order-144-rank-five-dot-floor/PROOF.md)
eliminates every partition with first product below \(-3\)
and also strengthens all later pair bounds. Partitions
\(3,5,7,9,11\) with no low row were closed in the
[positive-first replay](../2026-12-05-order-144-rank-five-positive-first/).
Partitions \(5,7,9\) with one low row were closed in the
[one-low replay](../2026-12-05-order-144-rank-five-one-low-positive/).
The seven remaining partitions are exactly those in
RANK5_PARTITIONS.tsv.

## Necessary support test

Let \(p\) be a profile with known frame norm \(q_p\). The
Gram basis and its inverse determine every profile pair
product exactly. In a valid graph all products are odd
integers at least \(-3\). Subtract the mandatory basis
profiles (one copy of each low basis row, five copies of
each high basis row). A profile's remaining occupancy is
bounded by dividing its remaining second-moment budget
in its own direction by \(q_p^2\), where its full budget
is \(320q_p\). A negative remaining second-moment budget
in any direction already contradicts the frame identity.
An optional high profile of capacity less than five,
or low profile of capacity zero, cannot be occupied.

For a profile \(p\) still under consideration, condition
on its presence, taking five mandatory copies if it is
high and one if low unless already mandatory. This
conditional test retains only mutually permissible
products with \(p\); a forbidden product with a mandatory
profile is itself a contradiction. Subtract the newly
required copies from the corresponding capacity, color
count, first moment and second moment. For any given
score on a scalar product, lower and upper attainable
sums are bounded by greedily filling from the lowest or
highest scores, respecting per-type capacity and the
number of slots. The code tests the first moment and both
bounds for scores \(z^2-tz\) over a finite list of slopes.
Using these intervals only gives necessary conditions.

The same capacity principle applies to the neighbors of
a representative of \(p\): exclude the representative
itself, pair products forbidden at an edge by the exact
common-neighbor bounds, and products \(-3\) with a
high endpoint, as proved in the product-floor checkpoint.
For each odd possible cross-degree, greedily bound the
neighbor-product sum separately by color. At least one of
these intervals must contain the exact eigenvector target
\((d_p-2)q_p\). If none does, \(p\) is impossible.
In each iteration only optional impossible profiles are
removed, or a mandatory failure rejects the basis. A
valid support would survive every iteration by induction.
Thus the exact C++ replay can safely reject every row it
marks closed.

## Residual certificates

Of the 545,915 bases across the final seven partitions,
the support test excludes 543,257. The remaining 2,658
original row indices are in the compressed index ledgers,
and the Python checker verifies a separate certificate on
each matching row. There are 2,657 scalar projection
certificates and one rational Farkas certificate, with
complete sequential coverage. The Farkas inequalities
include the \(-3\) edge restriction when the relevant
basis-neighborhood constraints are used. The checker
runs entirely with integers. Therefore the final
rank-five spectrum, and thus order 144, is excluded.
