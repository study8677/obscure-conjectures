# Coverage at orders 160 and 161

The corrected integral searches give 25 candidates at order
160 and none at 161. CASES.tsv maps the rows to rank-one
screening, the [axial argument](AXIAL.md), or the nine
exact Gram cases. The rank-one and determinant principles
are as in the [order-149 proof](../2026-12-05-integral-audit-through149/PROOF.md).
In restricted all-low or all-high bases, the opposite
trace is below one frame unit as needed. The all-class
case is 160_45_46_2.

In 160_13_14_5 the Gram norms are 3 and 5 and the lowest
root is 2. Every high vertex has degree 14 and total
neighbor deficit 10; each different profile costs at
least one, so it has four same-profile neighbors and
each high profile has size at least five. A high–high
dot below \(-1\) forces all cross edges between the
profiles, already too costly. A mixed dot below \(-1\)
forces at least five edges at the low endpoint of cost
at least five each, beyond its budget of six; other
deficits are nonnegative since mixed products are at
most 3. The low–low floor is \(-1\) directly.

In that rank-five case the expected high count in the
normalized Gram determinant sum is \(40\cdot5/112=200/112\).
The [determinant argument](../2026-12-05-order-144-rank-three-four/PROOF.md)
therefore guarantees positive mass on bases with at most
one high vector, and the Markov bound divided by the
number of such bases gives the integer determinant
cutoff used by the generator. The checker uses the
associated conditional basis-replacement bounds.
The final open basis then has 2,086 maximal-support
certificates, all exact.

In 160_23_26_3 the Gram norms are 9 and 21, with odd
products. A high vertex has budget 42 at degree 26 and
every different profile costs at least two. Thus every
high profile has at least six vertices. A high-involving
dot smaller than \(-7\) forces all edges between the
profiles. For a high–high pair this is impossible at
either endpoint by the budget. For a mixed pair, the
low endpoint would pay at least \(6\cdot18\) and could
recover at most \(17\cdot4\) from the remaining edges,
since a mixed product is at most 13. The net 40 exceeds
its budget 18. The low–low bound was already \(-7\).
This gives the strengthened generator floor.

The 160_35_38_2 residual is closed by two exact maximal
support certificates. For the rank-four 160_25_26_4
case the re-generated catalogue has 13,714 bases.
Of these, 1,380 fail exact projections, 7,948 fail
exact frame moments, 4,385 fail exact neighbor systems
and one remains at index 9250. Choose the least
canonical Gram key among maximum-volume high bases.
At equality in a single- or double-basis replacement,
a smaller key is prohibited. With these restrictions the
conditional checker verifies 718 optional-support deletions
and an exact final contradiction. No numerical discovery
step forms part of the verification.
