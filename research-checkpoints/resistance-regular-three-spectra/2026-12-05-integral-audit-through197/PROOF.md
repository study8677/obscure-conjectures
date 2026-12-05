# Exact closure of orders 196 and 197

Both corrected enumerators agree on ten integral candidates,
all at order 196. The [inherited rank-one and rank-two tests](../2026-12-05-integral-audit-through104/PROOF.md)
leave only the following three degree pairs.

## Degree 31/32, root 1 of multiplicity three

The positive roots are 1,28,35. The integer frame
\(B=(L-28I)(L-35I)-5J=918 E_1\) has squared norms 14
and 15, with only ten high vertices. At a high vertex
the eigenvector equation requires total neighbor product
\((32-1)\cdot15=465\). A distinct high profile has integer
product at most 14; a mixed product is at most 14 by
Cauchy–Schwarz and integrality. At most nine neighbors
can be identical high profiles and contribute 15.
Thus even the upper bound \(32\cdot14+9=457\) is below the
required total. This is a contradiction.

## Degree 24/26 and degree 31/33, rank four

For 24/26 with positive roots 2,21,28, the frame
\(B=(L-21I)(L-28I)-3J=494 E_2\) has squared norms 9 and
13 and populations 143 and 53. From the
[determinant counting argument](../2026-12-05-order-144-rank-three-four/PROOF.md),
the expected number of high rows in the normalized Gram
minor sum is \(53\cdot13/494\). A fraction at least
\(1-689/(2\cdot494)\) of the determinant sum arises from
bases with at most one high row. Maximize volume within
this eligible class. Its integer determinant cutoff is
430, and use only the replacement inequalities preserving
that class. The pair minima are \(-3,-4,-6\).

For 31/33 with positive roots 2,28,35, the frame
\(B=(L-28I)(L-35I)-5J=858 E_2\) has norms 14 and 18,
with 24 low and 172 high vertices. The total low squared
norm \(336<858\) ensures an all-high spanning basis.
A maximum-volume such basis has determinant at least
9365 by Cauchy–Binet and the complement-trace bound.
The pair minima are \(-5,-6,-8\). In both cases apply
the same integral profile and lattice square-class
rules as in the [preceding basis audits](../2026-12-05-integral-audit-through149/PROOF.md).

All 21,667 and 109,912 generated basis records are
respectively covered by exact projection, frame or
required-neighborhood certificates. The checker rejects
an omitted or duplicate basis index and checks each exact
integer inequality. The final ledger has no open row in
either case.
