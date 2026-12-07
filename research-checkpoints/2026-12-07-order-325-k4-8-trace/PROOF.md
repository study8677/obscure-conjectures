# Complete K4,8: fractional middle-trace lower bounds

Consider an ordinary high component with underlying simple bipartite
base K4,8 in the 32/33 and 36/37 degree rows. The base has 32 edges.
Use the [ordinary coordinate model and compressed-trace identity](../2026-12-07-order-325-balanced-trace-budget/PROOF.md)
and the [K3,9 mark argument](../2026-12-07-order-325-k3-9-trace/PROOF.md).
This component has rank 11 and squared common projection 8/3.

High roots are eᵢ+eⱼ across the bipartition. The span is perpendicular
to u=(1,1,1,1,−1,…,−1), and the common projection p has values 2/3
and 1/3 on the two sides. Its residual outside this component has
squared norm C=325/M−8/3, with M=35 or 39.

The cross sums of a low's coordinates must be zero or one. If two
hub coordinates differ, they differ by one and every leaf coordinate
must then be the same. So the bit array marks a subset of hubs,
replicated across the leaves. If hub coordinates are constant,
the array marks a subset of leaves, replicated across the hubs.
The projection y of the marked indicator to u-perpendicular has
that same array and is unique because the high roots span the space.
For k marks, y has squared norm q=k−k²/12, and s=y·p is 2k/3
on the hub side or k/3 on the leaf side.

Treat the all-one array as four hub marks. It has (s,q)=(8/3,8/3).
Seven leaf marks have (s,q)=(7/3,35/12). In both cases
(1−s)²>C(3−q), even at C=325/35−8/3, by exact arithmetic.
They are impossible by Cauchy–Schwarz: a low has total squared
norm three and dot one with the whole common vector. Thus all
hub arrays have k≤3 and all leaf arrays have k≤6.

Every leaf array now has q≥(11/8)s. A hub array with k=1 has
equality, k=2 has deficit (11/8)s−q=1/6, and k=3 deficit 1/2.
A double hub projection has q=5/3 and s=4/3. Three lows with
that projection would have residual squared norms 4/3 and each
pair of residuals dot at most −2/3, so their residual sum would
have squared norm at most zero. But that sum would have common
residual charge 3(1−4/3)=−1. Thus each of the six double subsets
appears at most twice. A triple hub projection has q=9/4, so two
lifts would have total dot at least q−(3−q)=3/2>1. Each of the
four triple subsets appears at most once. The aggregate deficit
from q≥(11/8)s is consequently at most 6·2/6+4/2=4.

The graph-vector sum is M times the common vector, giving
Σs=(8/3)M−32 over the lows. Counting the high trace as 64,
the compressed trace is at least 64+(11/8)((8/3)M−32)−4.
The exact expression from the trace identity is
99+(M−14)t+(M−9)(8/3)M/325. Thus t is at least
568/315 in the 32/33 row and 252/125 in the 36/37 row.
This does not exclude either complete row.
