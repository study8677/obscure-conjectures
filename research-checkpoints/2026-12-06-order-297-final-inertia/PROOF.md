# Order 297: the final spectrum is impossible

This eliminates the last order-297 spectrum for the [three-nonzero-eigenvalue existence question](https://arxiv.org/html/2611.21670v1#S8), not the general question. The [exceptional exclusion](../2026-12-06-order-297-exceptional-exclusions/PROOF.md) and [no-attachment argument](../2026-12-06-order-297-ordinary-no-attachments/PROOF.md) reduce the high graph to the line graph of a simple base, with one high vertex for each base edge. There are 129 such vertices. The [marked-star replay](../2026-12-06-order-297-marked-stars/PROOF.md) supplies 25 necessary possibilities \((a,b,c,k)\) at a base edge.

## Count the wedges shared by low neighbors

For a marked high with \(k\) low neighbors, let \(R\) be the number of one-low triangles, \(e\) the number of triangles with two lows, \(T\) its total triangles, and \(T_H\) its all-high triangles. Then \(e=T-T_H-R\) is exactly the number of edges among its \(k\) low neighbors. If \(D=a+b-2\) and \(s_1,\ldots,s_D\) count how many of these lows meet each high neighbor of the mark, then \(\sum_i s_i=R\). The number of unordered pairs of mark-neighbor lows sharing an additional high, counted with multiplicity, is \(\sum_i\binom{s_i}{2}\).

Two nonadjacent lows have total codegree at most three, and adjacent lows at most four. Both already share the mark, so the former can share at most two additional highs and the latter at most three. Thus
\[
 \sum_i\binom{s_i}{2}\le 2\binom{k}{2}+e.
\]
For a fixed \(R\) the left side is minimized by balancing the \(s_i\), since transferring one unit from a count to a count smaller by at least two decreases the sum. If \(R=Dv+w\) with \(0\le w<D\), its minimum is \((D-w)\binom{v}{2}+w\binom{v+1}{2}\). The exact replay checks all \(R\) with \(0\le R\le\min(6k,kD,T-T_H)\), \(R\ge128-7k-2T_H\), and \(0\le e\le\binom{k}{2}\). For completeness the low-low caps follow from \(P=3Q^2-21Q-2J\) of the marked proof: a low-low pairing is \(3d-5\) on edges and \(3d-2\) on nonedges, and cannot exceed the low diagonal 7.

The surviving 14 modes have the following two properties. Every base edge touches a host of degree 9, 10, or 11. Every edge between two such hosts is a \(9\)-\(9\) edge with eight common base neighbors. The replay checks both statements explicitly.

## Contradiction from the positive index

Call the degree-9, -10 and -11 base vertices hosts and let their number be \(t\). Since every base edge touches a host and each has degree at most 11, \(129\le11t\), so \(t\ge12\). Adjacent degree-9 hosts share eight other base neighbors. Their closed neighborhoods therefore coincide. Equality of closed neighborhoods is an equivalence relation, and distinct vertices of a class are adjacent. The host graph is consequently a union of cliques at degree 9 and isolated hosts at degrees 10 and 11.

Let \(B\) be the positive incidence matrix of the base, and \(U,V\) its host and nonhost row blocks. The high block of \(Q=18I-L\) is \(B^{\mathsf T}B\). The matrix \(M=UU^{\mathsf T}\) is \(8I+N\), where \(N\) is block diagonal with an all-ones block for each degree-9 host clique, a singleton 2 for each degree-10 host, and a singleton 3 for each degree-11 host. In particular \(N\) is positive semidefinite. The map \(z\mapsto U^{\mathsf T}z\) is injective. For \(x=U^{\mathsf T}z\), \(z\ne0\), we have
\[
x^{\mathsf T}(B^{\mathsf T}B-7I)x
 = z^{\mathsf T}(M^2-7M)z+\|VU^{\mathsf T}z\|^2>0,
\qquad M^2-7M=8I+9N+N^2.
\]
Extending by zero to the low vertices produces a \(t\)-dimensional positive subspace of \(Q-7I\). But from the exact Laplacian spectrum \(Q\) has eigenvalues \(18,15^{[9]},7^{[87]},0^{[200]}\), so only ten eigenvalues of \(Q-7I\) are positive. This contradicts \(t\ge12\).

No last spectrum survives at order 297. The [order 298 screen](../2026-12-06-orders-296-300-screens/PROOF.md) and [order 299 closure](../2026-12-06-orders-296-299-exclusions/PROOF.md) were already separate exact results.
