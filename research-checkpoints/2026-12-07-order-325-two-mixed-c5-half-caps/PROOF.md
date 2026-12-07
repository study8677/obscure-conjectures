# Two conditional C5 half-count upper bounds

In the order-325 degree-36/37 family with one non-star complete
base and cocktail/stars, the following two profiles remain after
the [six exact exclusions](../2026-12-07-order-325-mixed-pair-degree-triangle-exclusions/PROOF.md):

* K2,8 + S11 + S13 + 2 C5 + 2 C6;
* K2,8 + 2 S13 + 3 C5 + C6.

We prove that neither can contain a low which is half on two
C5 components. Their zero-pair branches remain unresolved.

## Half pair forces a larger counter

A C5 half has squared norm 3/2, owner charge 1/2 and five
high neighbors. A half pair on two C5s uses the full squared
norm three. An actual low integral on either owner can have
no C5 half elsewhere: a mark and a half use squared norm
5/2 and have odd total high count, with no budget for another
component since all nonzero projections cost at least 7/8.
Thus any low marking an endpoint is integral on both, and
its dot with the half pair forces it to mark both or neither.

The residual common squared norm R in the two cases is
373/420 or 92/105, strictly below one. Simultaneous marks on
both endpoints would give projected squared norm at least
two and common charge at least two; all extra local charges
in this family are nonnegative. The residual Cauchy bound
would give 1≤R, impossible. Hence if a half pair occurs,
its endpoints have no integral owner marks. The owner charge
equation then forces 58 halves at each endpoint, because a
C5 common axis has required low charge 39−10=29. Any other
C5 has at least 28 halves. The total C5 half counter would
therefore be at least 116 or 144.

## Exact upper caps

Use the [existing exact type model](../2026-12-07-order-325-one-complete-base-with-cocktails/PROOF.md)
and its charge, trace, sector and common-direction constraints.
For each of the two profiles a sparse integer weight vector
has nonnegative coefficients on all lower-bound rows and
positive coefficient on the C5 half counter. Its maximum
value on an allowed low type is m≤0. Thus the weighted value
at the necessary totals, when the half counter is the true H,
is at most 241m. The script computes the coefficient of H
and solves that one affine inequality, giving H≤86 and H≤98,
respectively, after flooring. These contradict the required
counts in the presence of a half pair. No full profile is
excluded by this conditional result.
