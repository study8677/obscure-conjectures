# Equitable degree classes in the order-204 root-one candidate

Suppose the degree set is 14/15 and the Laplacian spectrum is
\(0^1,1^9,12^{59},17^{135}\). As in the
[previous proof](../2026-12-05-order-204-root-one-no-k0/PROOF.md),
there are 48 low (degree-14) and 156 high (degree-15)
vertices. At every vertex the number of high neighbors is odd;
for a high vertex its number \(k\) of low neighbors is even
and cannot be zero. Its triangle count is \(71-k/2\).
The high nonedge and edge codegree bounds are 9 and 10.
A mixed edge has codegree \(B_{ij}+1\le8\), where
\(B=(L-12I)(L-17I)-J=176E_1\) has squared norms 7 and 8
on the two types. On the diagonal, \(LB=B\) gives
\(\sum_{j\sim i}(8-B_{ij})=8\) for a high vertex. Thus at
least seven of its 15 neighbors are high and share its Gram
profile (a mixed product is at most 7 by integrality).

## No generalized-line high vertex has only two low neighbors

Let \(H\) be the induced high graph with Gram matrix
\(2I+A_H\) from \(G=17I-L\). In a generalized line
component, base weights of the endpoints of a base edge sum
to its degree in \(H\) plus two. They have opposite parities
because every high degree in \(H\) is odd, so the base is
bipartite. Hosts with attachments have weight at most 11
by the high nonedge codegree bound. An attachment vertex has
degree at most nine in \(H\), so a high vertex with \(k=2\)
and induced degree 13 must come from a base edge. Its weights
sum to 15. It has 70 total triangles and at most 16 using a
low vertex by the mixed edge bound. The endpoint star formula
in the previous proof leaves only weights 2/13 and 3/12
for internal triangle count 54–70.

A base weight at least 13 is impossible: there are no
attachments at its host, and two edge-vertices in its star
have at least 11 high common neighbors, so could not be
adjacent copies of the same \(B\)-profile (their total
codegree would be 10). At the other endpoint an incident
edge has weight at most four, since the sum of the weights is
at most 17. There would be at most three other high neighbors
at that endpoint, fewer than the required seven same-profile
neighbors.

Consider a base vertex of weight 12. In the ordinary
coordinate representation of its line component the base
edge from this vertex to a smaller endpoint is represented
by \(e_v+e_s\). If two high vertices have equal \(B\)
profiles, their difference in the \(G\)-frame is in the
eigenspace of the frame operator of eigenvalue 5. This follows
from \(G^2-5G=B+J\), the equal columns, and the injection
from the vector span into its list of frame products.
For an adjacent pair this difference has squared norm 2,
so its total squared frame products equal 10. If an identical
neighbor of \(e_v+e_s\) met it at \(s\) instead of \(v\),
their vector difference would have coordinate 1 at \(v\)
and the cancelling component at a distinct base vertex on
the same side of the bipartition, or an auxiliary attachment
coordinate. All 12 base edges at \(v\) would have product
1 with the difference, already exceeding 10. Hence every
same-profile neighbor is in the star at \(v\). Each profile
in that star would have at least eight copies there, so the
12 edge-vertices all have the same profile. Each pair has
ten high common neighbors inside the star and total codegree
10, so their low-neighbor sets are disjoint.

For the marked weights 3/12, each of its two low neighbors
therefore shares with the marked vertex at most two high
neighbors (at the weight-three end) and at most one low
neighbor (the other low neighbor of the marked vertex).
Thus there are at most six triangles using either low
neighbor. But the internal count is at most 56 and the
total is 70, requiring at least 14. This contradiction
completes the generalized-line case.

## Exceptional components: paired low projections

Use the norm-12 dual-weight slices of the preceding proof.
At a marked high root with \(k=2\), choose its 13 high
neighbors from the slice. Let \(S\) be this set, and let
\(e(S)\) denote its induced edges. Their mutual products are
0 or 1. If the two low neighbors have masks \(X,Y\) of
neighbors in \(S\) and mutual adjacency \(\delta\), their
triangle identity is
\[
 e(S)+|X|+|Y|+\delta=70 .
\]
A low neighbor has \(|X|+\delta\le8\) common neighbors with
the marked vertex. A selected high neighbor's degree in \(S\),
plus its two mask indicators, is its exact codegree with the
marked vertex. This number is at most 10, and at least seven
selected high neighbors must attain 10 by the same-profile
bound. For any pair within \(S\), count common neighbors in
\(S\), plus the marked root and the two lows if applicable;
the total cannot exceed 9 or 10 according to nonedge or
edge. The two lows have at most \(8-\delta\) common neighbors,
since their pair formula is \(B_{ij}+1-\delta\le8-\delta\).

Each low's projection to the exceptional component span lies
in the dual lattice, has squared norm at most three, and pairs
to 1 with the marked root. The script enumerates all such
projected vectors: it bounds nonnegative simple products of
dominant weights by the diagonal of the inverse Cartan
matrix, then takes all simple-reflection orbits. Pair products
to selected high roots must be 0 or 1, thereby restricting
the masks. For two projections \(p,q\), Cauchy–Schwarz in
the orthogonal complement requires
\[
  (\delta-p\cdot q)^2\le(3-\|p\|^2)(3-\|q\|^2).
\]
The checker uses exact rational arithmetic for this mask
table, and exact integer arithmetic for the neighborhood
enumeration. The preliminary requirement that at least seven
selected high neighbors have local degree at least eight,
and that \(\sum_{j\in S}\max(0,8-d_S(j))\le6\),
follows from the two mask indicators and the total deficit
8 minus at least two units for mixed edges. These are only
pruning tests. None of the seven exceptional orbit cases
has a marked neighborhood with compatible paired low masks.

Thus every high vertex has even \(k\ge4\). The mixed edge
count is at least \(156\cdot4=624\), but at most
\(48\cdot13=624\) because each low has an odd number of
high neighbors and degree 14. Equality forces the stated
equitable partition.
