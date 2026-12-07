# Two cocktail-party components cannot coexist with two even 4-by-11 bases of size 28

In the order-325 degree 36/37 row, consider two 14-high cocktail-party
components and two ordinary components of 28 highs each. The latter
are line graphs of connected even bipartite bases with parts 4 and 11.

Since the 11 leaves have degrees two or four, 28 edges requires
eight degree-two leaves. They each omit a pair of hubs. Record the
six pair counts, summing to eight. Because the complete base would
give each hub odd degree eleven, every actual even-degree hub must
receive an odd number of omissions. Up to hub permutation, keeping
only connected bases and line-graph minimum degree six leaves seven
profiles. The checker enumerates those profiles exactly.

Use the [sector and multiplicity method](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md).
Let w be the hub coordinate sum; let u_B,v_B be the full leaf
coordinate sum and zero-sum squared norm, and u_X,v_X the same
quantities on the degree-two leaves. The comparison forms on
each retained low projection are
(58/45)u_B−u_X/45+(22/45)v_B+(8/45)v_X and
(58/45)w−u_X/45+(22/45)v_B+(8/45)v_X.
Each positive deficit is charged by the established residual
multiplicity cap, and we take the stronger bound from the two
forms for each base. Using the exact coordinate sums and the
sector trace lower bounds, the script derives a uniform
low trace of at least 2204/15. The compressed-frame conversion
gives fractional middle trace at least 4978/1875.

Each 14-high cocktail-party component uses at least
[97/125](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md)
of the fractional middle trace. Orthogonality of the four
component spans therefore gives a total of at least
2·4978/1875+2·97/125=12866/1875>6. This exceeds the full budget
and excludes the stated packing only.
