# A neighbor-budget contradiction for one order-204 spectrum

Assume a simple connected graph on 204 vertices with degrees 21 and
22 has Laplacian spectrum \(0^1,3^5,17^{67},24^{131}\). Its trace
gives 14 degree-22 vertices (high) and 190 degree-21 vertices (low).
The cubic identity is
\[
 (L-3I)(L-17I)(L-24I)=-6J .
\]
Modulo two, it gives \(L^3+L=0\). For a symmetric matrix over
\(\mathbb F_2\), the diagonal vector of its cube is the matrix
times its diagonal vector. The diagonal of \(L\) is the low
indicator modulo two. The displayed identity therefore makes
the number of low neighbors even at every vertex: at a low
vertex the diagonal term in \(L\) cancels the diagonal term
from \(L^3\). Each low vertex has an odd positive number of
high neighbors.

The centered Gram matrix
\[
 B=(L-17I)(L-24I)-2J=294E_3
\]
has squared norms 7 on lows and 10 on highs. For distinct
vertices the common-neighbor count is
\[
    B_{ij}+2+(d_i+d_j-41)A_{ij}.
\]
For two highs the maximum edge codegree is 15, and for a mixed
edge it is 12 because the integral mixed Gram product is at
most \(\lfloor\sqrt{70}\rfloor=8\).

Let \(k\) denote the number of low neighbors of a high vertex.
The diagonal of the cubic identity gives \((L^3)_{ii}=11800\);
the signed walk expansion is \(12100-k-2T\), where \(T\)
counts triangles through that vertex. Therefore \(2T=300-k\).
The codegree bounds imply
\[
    300-k\le15(22-k)+12k=330-3k,
\]
so \(k\le15\). Since k is even and at most 13 vertices can
be high neighbors, \(k\) is 10, 12, or 14.

There are at least 190 mixed edges because every low has a high
neighbor, and at most \(14\cdot14=196\) mixed edges. A low
with more than one high neighbor has at least three, so there
are at most three such lows. At least one high vertex \(v\)
has \(k=14\), since otherwise there would be at most 168
mixed edges. At \(v\), the edge-codegree upper bounds total
288 while the exact sum is 286. Any high neighbor with a
distinct Gram profile costs at least one unit from this slack,
because product 10 between squared-norm-10 vectors would
make them equal. Thus at least six of the eight high neighbors
share the profile of \(v\). At least twelve of its fourteen
low neighbors have mixed Gram product 8 for the same slack
reason. Choose one such low neighbor \(u\) having only one
high neighbor, possible because at most three lows have more.

There are at least seven high vertices \(w\) with the profile
of \(v\), including \(v\). For each one, \(B_{uw}=8\),
so by the codegree formula \(u,w\) have at least ten common
neighbors whether or not they are adjacent. At most one common
neighbor is high, and at most three of the low common neighbors
have more than one high neighbor. Thus each such \(w\)
has at least six low common neighbors with \(u\) whose only
high neighbor is \(w\). These sets are pairwise disjoint:
each low in them has only one high neighbor. This forces at
least \(7\cdot6=42\) low neighbors at \(u\), contradicting
its degree 21 and its one high neighbor. The spectrum is
impossible.
