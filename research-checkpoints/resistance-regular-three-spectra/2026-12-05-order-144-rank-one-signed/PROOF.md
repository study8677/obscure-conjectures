# Order 144: no graph with degree pair 55/58 and spectrum (6,48,60)

Suppose a graph has those degrees and spectrum (0^1,6^1,48^{19},60^{123}).
The Laplacian trace forces 126 vertices of degree 58 and 18 of degree 55.
Let (A,D,L=D-A) be its adjacency, degree and Laplacian matrices.
The polynomial (f(t)=(t-48)(t-60)) gives (f(L)=20J+2268E_6).
Using ((L^2)_{ii}=d_i^2+d_i), the diagonal of (2268E_6)
is 0 at degree 55 and 18 at degree 58. Thus
(E_6=xx^T/126), with (x_i=0) at low-degree vertices and (x_i=pm1)
at high-degree ones. The two high sign classes each contain 63
vertices, since (x^Tmathbf1=0). Also (Ax=(D-6I)x).

Let (G=60I-L). The matrix (P=G-(5/12)J-(3/7)xx^T=12E_{48})
is positive semidefinite. Represent it by vectors (p_i).
For high vertices (i), (|p_i|^2=97/84). If an edge joins
opposite high signs (x_a=1,x_b=-1), we have
(|p_a-p_b|^2=2/7). For any other high vertex (j),
[
left(A_{aj}-A_{bj}-(6/7)x_jight)^2
 le (2/7)(97/84)=97/294 .
]
For a difference in ({-1,0,1}), this forces
(A_{aj}-A_{bj}=x_j). So each of the other 124 high vertices
would be adjacent to exactly one endpoint; together with
edge (ab) this gives 126 incidences, beyond the total
degree (58+58=116). There can be no opposite-sign high edge.

By the eigenvector equation each high vertex now has exactly 52
neighbors in its own high sign class. Since that class has size
63, it contains a nonadjacent pair of high vertices. They have at
least (2cdot52-61=43) common neighbors within their sign class.
But (G^2=12G+20J+18xx^T). At any distinct high vertices (i,j),
this gives exactly (8A_{ij}+20+18x_ix_j) common neighbors.
For this pair that is 38, a contradiction. This excludes that
single spectrum, irrespective of the resistance assumption.
