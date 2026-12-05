# No degree-19/20 graph has spectrum \(0^1,3^7,15^{37},22^{153}\)

Suppose such a graph exists. The Laplacian trace gives 18
low vertices (degree 19) and 180 high vertices (degree 20).
Let \(H\) be the high induced subgraph. We use two frames:
\(G=22I-L\succeq0\), whose low and high vector squared
norms are 3 and 2, and
\[
 B=3(L-15I)(L-22I)-5J=684E_3
\]
with low and high squared norms 16 and 25. Here \(E_3\)
is the spectral projector. The \(G\)-product of distinct
vertices is their edge indicator. Every \(B\)-product is
1 modulo 3, and for distinct vertices
\[
 |N(u)\cap N(v)|=(B_{uv}+5)/3+(d_u+d_v-37)A_{uv}.
\]
Thus a mixed edge has at most 10 common neighbors:
a mixed \(B\)-product is at most 19 by Cauchy–Schwarz
and congruence. A high nonedge also has at most 10
common neighbors since \(B_{uv}\le25\).

## At least 108 high vertices have just one low neighbor

The cubic identity is \((L-3I)(L-15I)(L-22I)=-5J\).
Modulo 2, \(L^3+L=J\). Since the diagonal of the cube
of a symmetric matrix over \(\mathbb F_2\) is \(L\,\mathrm{diag}(L)\),
the number of low neighbors of every vertex is odd:
\(\mathrm{diag}(L)\) is the low indicator, and
\(L\,\mathrm{diag}(L)+\mathrm{diag}(L)=\mathbf1\).
Every low vertex therefore has an even number of high
neighbors, at most 18. If \(a\) high vertices have just
one low neighbor, the total number of cross edges
satisfies \(a+3(180-a)\le18\cdot18\), so \(a\ge108\).
Call these high vertices marked for the rest of the proof.
Equivalently, their degree in \(H\) is 19.

For a high vertex with \(k\) low neighbors the diagonal
of the cubic relation is
\((L^3)_{ii}=40(20^2+20)-441\cdot20+985=8965\).
The walk expansion of \(L^3\) at that vertex is
\(20^3+2\cdot20^2+(400-k)-2T\), where \(T\) counts
its triangles. Thus \(2T=235-k\). A marked vertex has
117 triangles and at most 10 contain its unique low
neighbor. Therefore it belongs to between 107 and 117
triangles internal to \(H\).

## No generalized-line component has a marked vertex

Use the usual generalized line graph model: a simple
base graph has an attachment of \(a_v\) antipodal pairs
at a base vertex \(v\). In orthonormal coordinates its
base-edge roots are \(e_v+e_w\), and attachment roots are
\(e_v\pm f_{v,j}\). Write \(w_v=d_{\mathrm{base}}(v)+2a_v\).
A base-edge vertex has \(H\)-degree \(w_v+w_w-2\), and
an attachment vertex has degree \(w_v-2\). Each component
with an edge-vertex can be represented with connected
base graph; a pure attachment component has even degree
and cannot occur here.

All \(H\)-degrees are odd by the parity argument. Thus
base edges join opposite weight parities, and any
attachment host has odd weight. An antipodal attachment
pair is a high nonedge and has at least \(w_v-2\) common
neighbors already in \(H\). The high nonedge bound
gives \(w_v\le12\) at any attachment host. In particular
a marked vertex cannot itself be an attachment vertex.

A marked base-edge vertex \(uv\) has \(w_u+w_v=21\).
Because the base graph is bipartite, its count of
internal triangles is
\[
 \binom{w_u-1}{2}+\binom{w_v-1}{2}-(a_u+a_v).
\]
The two stars have no triangles crossing between their
neighbor sets, and each antipodal pair removes exactly one
triangle. Since \(a_u+a_v\le9\), the only possible weight
pairs reaching the required interval are \(4,17\) and
\(5,16\). The first has baseline 123 and needs at least
six attachments at the endpoints. Neither endpoint could
host any (4 is even and 17 is above 12). Only \(5,16\)
remains.

Let \(x\) be the \(G\)-vector of the unique low neighbor
of the marked edge-vertex \(uv\) of weights \(5,16\).
We can view its orthogonal projection onto this component
in the coordinates above, by an isometry of the high
span. Call an edge or attachment vertex *selected* when its
root has dot 1 with \(x\). Let \(m_5,m_{16}\) count such
vertices at the two base endpoints, counting \(uv\) at both.
Only the weight-5 endpoint can have attachments, say \(a\),
with \(a\le2\). The triangle count is \(111-a\), so the
mixed codegree at \(uv,x\) is \(6+a\). Since every common
neighbor is high and shares one of the two base endpoints,
\(m_5+m_{16}=8+a\). Therefore \(3+a\le m_{16}\le7+a\).

Orient the base coordinates by taking the coordinate of
\(x\) on an odd-weight vertex as its potential, and the
negative of its coordinate on an even-weight vertex.
An edge's root then evaluates to its odd potential
minus its even potential, always 0 or 1. At the even
weight-16 vertex the potential is \(s\); its 16 odd
neighbors have potentials \(s\) or \(s+1\), with \(m_{16}\)
of the latter. The squared norm on these 17 coordinates
is at least \(m_{16}(17-m_{16})/17\), which exceeds 3
for \(4\le m_{16}\le9\). The low squared norm is 3.
Thus \(m_{16}=3,\ a=0,\ m_5=5\).

The marked weight-5 endpoint has all five base edges
selected. Its other four even neighbors therefore have
potential \(s\). We now know 18 distinct base coordinates
of signed value \(s\) and three of value \(s+1\), all the
exceptions on the odd side. Every other base potential
differs from \(s\) by an integer, by connectedness.
If another value differs from \(s\), the squared norm
on those 22 coordinates is at least \(72/22>3\): the
sum of squared pairwise differences is at least the
54 from the original coordinates, plus 18 to the new
one. Thus there are exactly three exceptions.

The 21 known squared coordinates use norm at least
\(54/21=18/7\), leaving at most \(3/7\). No high vertex
outside this component can be selected, since such a
norm-two vector orthogonal to the component would need
residual squared norm at least \(1/2\) for dot 1.

If this component has any attachment, at its odd host
the two dots \(p\pm f\) must belong to \(\{0,1\}\), so
its base coordinate \(p\) is \(0,1/2,\) or \(1\).
The 21 known values give \(18s^2+3(s+1)^2\le3\), so
\(-2/7\le s\le0\). An odd host has coordinate \(s\) or
\(s+1\); in either case the attachment requirement forces
\(s=0\). Then the three exceptional coordinates exhaust
the squared norm 3, and every auxiliary coordinate is
zero. The total selected vertices in \(H\) equal the
sum of the weights of the three exceptional odd-side
vertices: all their base edges are selected, as are
their own attachment roots, and no other roots are.
Without attachments the same count is the sum of their
base degrees. In either case this is odd, contradicting
even high-neighbor parity at the low vertex \(x\).

## Exceptional components cannot supply 108 marked vertices

We use the classical classification of
[Cameron, Goethals, Seidel and Shult](https://doi.org/10.1016/0021-8693(76)90162-9).
The integral lattice generated by the high roots in a
connected component of \(H\) has an irreducible simply
laced root system: it is spanned by its norm-two roots,
which are preserved by their lattice reflections, and
connectedness excludes an orthogonal decomposition.
The \(A\) and \(D\) types give generalized line graphs.
Every remaining intrinsic lattice consequently has type
\(E_6,E_7,\) or \(E_8\). Distinct high vertices give
distinct roots, since their off-diagonal \(G\)-products
are 0 or 1.

Set \(t=(\sum_i v_i)/22\), where \(v_i\) are all
198 vectors of \(G\). Its row sums are 22, so
\(t\cdot v_i=1\) for every vertex and
\(\|t\|^2=198/22=9\). In a high component \(C\),
write \(t_C\) for the orthogonal projection onto
its root span. It belongs to the dual lattice,
pairs to 1 with each high root and has squared
norm at most 9. Thus the high roots lie in the
slice of roots with product 1 with \(t_C\).

The exact [root-slice certificate](CERTIFICATE.json)
enumerates the possible dominant \(t_C\). The finite
Weyl group can put it in the dominant chamber:
maximize its product with the sum of fundamental
weights over the orbit, and any negative simple
product could be improved by reflection. Its
simple products form a nonnegative integer vector
\(k\); its squared norm is \(k^T A^{-1}k\) for the
Cartan matrix \(A\). All entries of \(A^{-1}\) here
are positive, so each index range is bounded
independently by the diagonal term and the bound 9.
The script generates the roots by simple reflections
and checks all 31 resulting dominant weights. For
each, the degree of a slice root counts its neighbors
of dot 1 in the whole slice, an upper bound on its
degree in any selected graph.

Only two slices have any possible vertex of degree
19: \(E_8\) with \(t_C\) squared norm 2 or 4, with
respectively 56 and 64 roots. In the norm-two slice,
the exact involution \(\alpha\mapsto t_C-\alpha\)
pairs roots of dot \(-1\), so at most 28 roots can
be selected. In the norm-four case we use the
cruder full-slice bound 64.

For an eligible \(E_8\) component, the projection
\(x_C\) of any low vector is in its dual lattice.
The \(E_8\) lattice is even unimodular (the Cartan
matrix has determinant 1 and even diagonal), so
a nonzero projection of squared norm at most 3
has squared norm 2. Different high component spans
are mutually orthogonal. A low vertex, of squared
norm 3, can thus serve at most one eligible \(E_8\)
component. Moreover
\[
 \sum_{\text{low }x} x_C\cdot t_C
   =22\|t_C\|^2-|C|,
\]
by projecting the total vector sum and using
high-root products 1.

If \(\|t_C\|^2=2\) and \(|C|\le19\), each low
contributes at most 2, so at least
\(\lceil(44-19)/2\rceil=13\) contribute nonzero
projections. If \(|C|\ge20\), contribution 2
would require \(x_C=t_C\), making that low adjacent
to all \(|C|>19\) high vertices. Every contribution
is then at most 1, so there are at least
\(44-28=16\) nonzero projections. In the norm-four
case every contribution is an integer at most
\(\lfloor\sqrt8\rfloor=2\), so at least
\((88-64)/2=12\) nonzero low projections are required.

There are only 18 low vertices, hence at most one
eligible exceptional component. It contains at most
64 marked vertices. Generalized line components
contain none, and the other root slices have degree
at most 18. This contradicts the required 108.
