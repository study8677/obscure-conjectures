# Coverage of the rank-three and rank-four Gram ledgers

The interpolation identity and square-class condition are as in
the [order-135 audit](../2026-12-05-integral-audit-through135/PROOF.md).
For the rank-three case the integer frame is
\(B=4((L-18I)(L-26I)-(18\cdot26/144)J)=1232E_4\),
with 84 low and 60 high rows of squared norms 19 and 35.
The pair products are congruent to \(-13\bmod 4\) and bounded
below by \(-21,-25,-29\) for low-low, mixed and high-high pairs.
Choose a maximum determinant Gram basis over all triples. The
sum of their Gram determinants is \(1232^3\) by Cauchy–Binet,
giving an integer minimum 3838. Every replacement coefficient
has absolute value at most one.

For rank four the frame is
\(B=(L-18I)(L-24I)-3J=352E_2\), with 88 low and 56 high rows
of squared norms 9 and 11. The pair minima are \(-3,-4,-5\).
Choose a maximum determinant basis among quadruples with zero
or one high row. To see that such a basis exists with the
enumerated determinant threshold, let \(M\) be the sum of
outer products of the high frame rows in orthonormal coordinates.
The low rows have outer-product sum \(352I-M\). Cauchy–Binet
expresses the coefficient of \(t^k\) in
\[
  \det(352I-M+tM)/352^4
\]
as the normalized sum of determinants of bases with \(k\) high
rows. Diagonalizing \(M\), this is a probability generating
polynomial for a sum of independent Bernoulli variables with
mean \(\mathrm{tr}(M)/352=616/352\). The mass at \(k\le1\) is
at least \(1-616/(2\cdot352)=1/8\) by Markov's inequality.
Dividing its Gram determinant sum by
\(\binom{88}{4}+56\binom{88}{3}\) gives integer lower bound
227 for the maximum. The replacement coefficient bound holds
where that replacement leaves at most one high basis row.

For either basis, perfect Gram profiles are enumerated with the
integral norm, color and pair bounds. Given the basis, the unknown
profile populations must have the correct class counts, zero
first moment and the projector second moments. At selected basis
vertices one may further enforce the exact degree and eigenvector
equations on the neighbor populations, together with compulsory
or forbidden edges from the common-neighbor bounds. Each
projection certificate violates a scalar first/second moment
bound; each Farkas certificate is an integer combination of the
specified necessary inequalities with negative constant and
nonnegative coefficients on the nonnegative unknowns. The
replay checks one certificate for every enumerated viable basis,
with no omitted or duplicated row.
