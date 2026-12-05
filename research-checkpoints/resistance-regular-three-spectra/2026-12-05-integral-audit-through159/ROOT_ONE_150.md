# Excluding both order-150 spectra of degrees 12 and 13 with roots 1,10,15

Suppose there is an order-150 graph with degrees 12,13 and
positive Laplacian eigenvalues 1,10,15. The two screened
possibilities have either 6 or 132 vertices of degree 13.
Call a vertex of degree 13 high, and all others low. Let E be
the orthogonal projection onto the eigenspace at 1 and let
B=126 E=L²−25 L+150 I−J. It is integral, has row sum zero,
satisfies B²=126 B, and is a Gram matrix of vectors w_i
with squared norms q_i=5 (low) or 6 (high).

For each i, the sum over its neighbors j of q_i−B_ij is
q_i, by LB=B. Every summand is nonnegative: for a mixed pair
the integral dot is at most floor(sqrt(30))=5, and for a
same-class pair one uses Cauchy–Schwarz. A negative dot would
cost more than the total q_i, so no edge has one. At nonedges
B_ij is the common-neighbor count minus 1, hence all entries
of B lie at or above −1.

At a high vertex, each neighbor of a distinct Gram type
costs at least one (a dot of 6 occurs only for identical high
vectors). The deficit budget six and degree thirteen require
at least seven same-type neighbors. Every high type therefore
has multiplicity at least eight. This already excludes six
high vertices.

Assume there are 132 high vertices and 18 low vertices.
For any high vertex i,
   
    sum_j (B_ij+1)(6−B_ij) = 6*150 −126*6 = 144,
   
by zero row sum and (B²)_ii=126·6. Every summand is
nonnegative. If j belongs to a distinct high type, the
dot t=B_ij lies from −1 through 5. Whenever t is not −1,
(t+1)(6−t) is at least six. Consequently for a high type T
of size h, at most 24 high vertices of other types have dot
at least zero with T, and at least 108−h high vertices have
dot −1 with T.

Set C=B+J. This is a nonnegative integer matrix and LC=C−J.
For any u,v with C_uv=0,
   
    sum_{w adjacent to u} C_wv = 1.
   
Thus exactly one neighbor w has C_wv=1. A neighbor of the
same type as u cannot serve, since its C-entry to v is zero
as well.

Suppose a high vertex u of type T has no low neighbor. It
has at most six neighbors of other types, all high. Fix
such a neighbor w. Its dot with T is an integer from zero
to five (because w is adjacent to u and is of different
type), so the h vertices of T use at least 6h of its
budget of 144. Each high target v with C_uv=0 and C_wv=1
is outside T and contributes another six to that budget.
Thus w covers at most 24−h of the high zero targets of u.
The total coverage is at most 6(24−h), but it must be at
least 108−h. This would force 5h≤36, contradicting h≥8.
Hence every high vertex has a low neighbor.

Finally the cubic relation gives
(L³)_ii=26(d_i²+d_i)−175 d_i+149. At a high vertex
this is 2606. Expanding L³ on the diagonal, if j is the
number of high neighbors and T_i the number of triangles
at that vertex, gives 2T_i=85+j. Hence j is odd and
the number 13−j of low neighbors is even. We just showed
it is positive; therefore the cross-edge count is at least
2·132=264, exceeding the total degree 12·18=216 of low
vertices. This contradiction finishes both candidates.

This is a finite-order obstruction, not a solution for
arbitrary order and not a claim of formal Lean validation.
