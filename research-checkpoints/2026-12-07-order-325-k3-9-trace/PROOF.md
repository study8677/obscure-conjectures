# Fractional middle-trace cost of the complete bipartite base K3,9

For the high component given by the ordinary line graph of K3,9,
use the [ordinary coordinate model and fractional trace identity](../2026-12-07-order-325-balanced-trace-budget/PROOF.md).
Its rank is 11, it has 27 high vertices, and the squared common-vector
projection is 9/4. This is a bound within the two order-325 rows.

Represent high roots by eᵢ+eⱼ across the bipartition. The component
span is perpendicular to u=(1,1,1,−1,…,−1). Its common projection p
has 3/4 on the three hub sites and 1/4 on the nine leaf sites.
All hub-leaf sums of a projected low are zero or one. If the hub
coordinates are not constant, two differ by one and every leaf
coordinate must then be the same. The bit array is consequently
the indicator of a subset of hubs, replicated across all leaves.
If hubs are constant the bit array instead marks a subset of leaves.
The projected indicator of those k sites is the unique projection
with that bit array (the high roots span the component). Squared
norm is q=k−k²/12; charge s=y·p is 3k/4 for hubs or k/4 for leaves.

The all-one array (mark every hub, or every leaf) has q=9/4 and
27 high neighbors within the block. The
[short residual lemma](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md)
excludes it: its residual squared norm is 3/4, so the low cannot
touch any outside high, while total high-neighbor parity must be even.
Thus hub marks have k=1 or 2, and leaf marks have at most eight.

Each double-hub subset occurs at most twice: its projected norm
squared is 5/3, so each residual has squared norm 4/3, and two
residuals have dot at most 1−5/3=−2/3. Any three have sum of squared
norm at most zero, whereas their common residual charge is
1−3/2=−1/2, and the charge of their sum is nonzero.
In the 32/33 row each double-hub subset occurs at most once:
two copies would have at least 18 common high neighbors, above
the [low common-neighbor bound](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md)
of 14+3ε≤17 for two distinct lows (ε is their adjacency bit).

For a hub mark the singleton has q=11/12 and the double has
q=2·11/12−1/6. For a leaf mark q≥k/3 since k≤8.
Compare against (11/9)s: this costs exactly 11k/12 at hubs
and 11k/36≤k/3 at leaves. Thus Σq≥(11/9)Σs−d/6, with d≤3
or 6 total double-hub projections counted with multiplicity.
The sum of all vertex vectors is M times the common vector,
so Σs=(9/4)M−27 over the lows. For M=35 and M=39 this gives
low trace at least 251/4 and 293/4, respectively.

The 27 highs contribute 54 to the compressed frame trace.
With fractional middle trace t the trace identity is
99+(M−14)t+(M−9)(9/4)M/325. Comparing the bounds gives
t≥229/420 for 32/33 and t≥403/500 for 36/37.
No spectral row is excluded by this alone.
