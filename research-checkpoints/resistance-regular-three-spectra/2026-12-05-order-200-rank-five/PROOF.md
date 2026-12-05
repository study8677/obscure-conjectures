# The degree-27/28 rank-five spectrum at order 200 is impossible

Assume a connected simple graph of degree set {27,28} has Laplacian
spectrum \(0^1,6^5,20^{27},30^{167}\). The trace gives 20 low
(degree 27) and 180 high (degree 28) vertices. Write \(H\) for
the induced high graph, and let \(k\) count low neighbors of a high
vertex. The polynomial identity
\[
(L-6I)(L-20I)(L-30I)=-18J
\]
implies \(L^3=0\) modulo 2. For a symmetric matrix over
\(\mathbb F_2\), cancellation of the nondiagonal terms of the
quadratic form shows \(\mathrm{diag}(L^3)=L\mathrm{diag}(L)\).
Here the diagonal of \(L\) is the low indicator modulo 2.
Thus each low vertex has an odd number of low neighbors and at
most 26 high neighbors, and every high \(k\) is even.

The rank-five positive semidefinite Gram matrix
\[
B=(L-20I)(L-30I)-3J=336E_6
\]
has low and high squared norms 3 and 9. For distinct vertices
\[
|N(i)\cap N(j)|=B_{ij}+3+(d_i+d_j-50)A_{ij}.
\]
The high nonedge codegree is at most 12, the high edge codegree
at most 18, and the mixed edge codegree at most 13 (the integer
mixed Gram product is at most 5 by Cauchy–Schwarz).
Using \(LB=6B\) on the diagonal, the sum over all neighbors
of a high vertex of \(9-B_{ij}\) is 54. All terms are
nonnegative and each mixed edge costs at least 4, so \(k\le12\)
using evenness. All degrees in \(H\) are therefore at least 16.
Also the cubic identity gives
\((L^3)_{ii}=56(28^2+28)-900\cdot28+3600-18=23854\).
The signed walk expansion gives \((L^3)_{ii}=24304-k-2T\).
Consequently a high vertex is in \(T=225-k/2\) triangles.

## Generalized line components cannot contain k=0 or k=2

The Gram matrix \(G=30I-L\) restricts on \(H\) to
\(2I+A_H\). Use the generalized line graph classification of
[Cameron, Goethals, Seidel and Shult](https://doi.org/10.1016/0021-8693(76)90162-9).
For a base vertex let its weight be its base degree plus twice
the number of cocktail-party attachment pairs. An attachment
vertex hosted at weight \(w\) has degree \(w-2\) in \(H\);
two opposite attachment vertices have that many common high
neighbors. The high nonedge bound forces attachment hosts to
have weight at most 14. A base vertex of weight at least 21
therefore has no attachments and has at least two incident
base edges whose edge-vertices have at least 19 common high
neighbors. This violates the high edge bound. All weights
are at most 20.

A base-edge vertex with endpoint weights \(a\le b\) has
\(H\)-degree \(a+b-2\). Its internal triangle count is at
most
\[
\binom{a-1}{2}+\binom{b-1}{2}+a-1.
\]
The two endpoint stars contribute at most the two binomial
terms. A triangle crossing between the stars uses a common
base neighbor of the two endpoints, of which there are at
most \(a-1\). Attachments add no crossing triangle.
A vertex with \(k=0\) or 2 is not an attachment vertex, by
its degree. If \(k=0\), the weights sum to 30 and the
bound is at most 216, below the required 225.
If \(k=2\), the weights sum to 28 and at least
\(224-2\cdot13=198\) triangles are internal, because each
triangle using a low vertex contains one of the two mixed
edges. Only weights \(8,20\) reach 198 under the bound.
If the two endpoints had a common base neighbor \(w\),
the edge joining \(w\) to weight 20 has at least two low
neighbors (\(k=0\) was ruled out), so the weight of \(w\)
is at most 8. Then the edge joining \(w\) to weight 8
would have degree at most 14 in \(H\), impossible. Without
a common base neighbor the triangle bound is 192, a
contradiction.

## Exceptional components cannot supply enough k=2 vertices

The exceptional components correspond to the simply laced
root systems \(E_6,E_7,E_8\), as in the
[earlier root-slice reduction](../2026-12-05-order-198-rank-seven-closed/PROOF.md).
Distinct high vertices are distinct length-squared-two roots
with mutual products 0 or 1. If \(u_i\) are all the vectors
of \(G\), then \(t=\sum_i u_i/30\) has squared norm \(20/3\)
and pairs to one with every vertex. Its component projection is
a dual-lattice vector with squared norm at most \(20/3\).
The [exact certificate](CERTIFICATE.json) checks the finite dominant
dual weights via the inverse Cartan matrices and enumerates
their root slices by simple reflections. No slice has maximum
degree 28, and degree 26 is possible only in the \(E_8\)
norm-two slice. This slice has 56 roots with disjoint forbidden
pairs \(a,t_C-a\) of product -1, giving a component cap of 28.
The projections on distinct high components are orthogonal,
so at most three components can use squared norm two each.
At most 84 high vertices in all can have \(k=2\).

There are no high vertices with \(k=0\). If \(x\) high
vertices have \(k=2\), the mixed-edge budget gives
\(2x+4(180-x)\le20\cdot26\), hence \(x\ge100\).
This contradicts 84 and excludes the spectrum.
