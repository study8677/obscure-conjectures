# Every high vertex has a low neighbor in the root-one candidate

Assume a graph on 204 vertices with degrees 14 (low) and 15
(high), and Laplacian spectrum \(0^1,1^9,12^{59},17^{135}\).
The trace gives 48 low and 156 high vertices. The cubic formula
\((L-I)(L-12I)(L-17I)=-J\) reduces to \(L^3+L=J\) modulo 2.
Since \(\mathrm{diag}(L^3)=L\,\mathrm{diag}(L)\) over
\(\mathbb F_2\) and \(\mathrm{diag}(L)\) is the high
indicator, each vertex has an odd number of high neighbors.
Thus \(k\), the number of low neighbors of a high vertex, is even.

The matrix \(B=(L-12I)(L-17I)-J=176E_1\) gives high squared
norm 8. For a pair of high vertices their common-neighbor count
is \(B_{ij}+1+A_{ij}\); it is at most 9 on a nonedge and 10
on an edge. The cubic formula on a high diagonal gives 3908.
The signed walk count is \(4050-k-2T\) where \(T\) counts
triangles through the vertex. Therefore if \(k=0\), the vertex
has 15 high neighbors and exactly 71 edges among them.
Each of its neighbors has at most 10 neighbors in that
15-vertex neighborhood, by the high edge codegree bound.

## Generalized line components

Let \(H\) be induced by the high vertices. The positive semidefinite
\(G=17I-L\) restricts to \(2I+A_H\). Use the generalized
line classification in the [earlier structural proof](../2026-12-05-order-198-rank-seven-closed/PROOF.md).
For a base vertex with \(a\) attachment pairs, its weight is
base degree plus \(2a\). An opposite attachment pair shares
at least \(w-2\) high neighbors, so a host has \(w\le11\).
An attachment vertex cannot have high degree 15 since its
degree is \(w-2\). A base edge has high degree equal to the
sum of its endpoint weights minus two. All high degrees are
odd, so every base edge connects weights of opposite parity;
the base is bipartite. At degree 15 the weights sum to 17.
Triangles through that edge-vertex within the high graph are
\(\binom{a-1}2+\binom{b-1}2\) minus the total number of
attachment pairs rooted at its two base endpoints, because
the base is bipartite and a cocktail-party pair removes
one adjacency. For each weight pair with sum 17, the
possible triangle counts do not contain 71, as the exact
arithmetic checker verifies.

## Exceptional components

The norm-two high roots in an exceptional component belong to
\(E_6,E_7,E_8\). The sum of all vectors of \(G\), divided
by 17, has squared norm \(204/17=12\) and pairs to one with
each high root. Its component projection lies in the dual
lattice with squared norm at most 12. The script enumerates
every dominant dual weight in that bound by the inverse Cartan
matrix and every root by simple reflections, as in the earlier
root-slice argument. For each eligible slice, simple reflections
at indices where the dominant dual weight has zero simple
product preserve the slice. The script partitions the slice
into their orbits and tests a representative; all roots
within one orbit have equivalent neighborhoods.

For a possible marked high root, each of its 15 high neighbors
must be a slice root with product 1 to it, and the selected
roots have no negative pair products. The exact C++ verifier
enumerates their 15-element subsets. It demands 71 edges
among the selected neighbors, maximum local degree 10, and
for each selected pair no more than 10 common high neighbors
on an edge or 9 on a nonedge. For this last bound the checker
counts the common neighbors within the selected set and adds
the marked root; any additional common neighbors could only
increase the count. No subset passes in the seven tested
orbits. Thus \(k=0\) is impossible in every component, and
parity gives \(k\ge2\).
