# Additional rank-six reductions at order 198

For the degree-15/16 spectrum with positive roots 3,11,18,
the [structural checkpoint](../2026-12-05-order-198-rank-six-structure/PROOF.md)
proves the Gram floor and at-least-three high multiplicities.
The [previous partition checkpoint](../2026-12-05-order-198-rank-six-upper-pairings)
documents the exact six-dimensional Gram generator.

In an all-high basis with first pair product 2, canonical
ordering forces the second pair product to be at least 2;
strict Cauchy–Schwarz gives at most 4. The 2,2 subpartition
has 39,079 exact capacity witnesses. The 2,3 and 2,4
subpartitions are empty. This closes the entire no-low
first-product-2 partition. Also, in a one-low basis, the
first/second product pair 1,3 yields no basis. This latter
case is only one subpartition of first product 1.

## An independent structural restriction on line components

In the candidate graph let \(H\) be induced by the high
vertices. The principal submatrix of \(18I-L\) on \(H\)
is \(2I+A_H\). With \(k\) low neighbors, a high vertex
has at least \(k+1\) identical high neighbors in the
rank-six frame by the neighbor-deficit argument. Thus
\(k\le7\), and it is odd and positive. Therefore
all degrees in \(H\) are 9, 11, 13 or 15.

If a component of \(H\) is a generalized line graph,
there are no cocktail-party attachments. An attachment
pair is nonadjacent and shares its \(H\)-degree neighbors,
at least nine, while any high nonedge has codegree at
most \(5+1=6\) by the frame bound. Thus this component
is an ordinary line graph of a simple base graph.
The base degrees at the ends of any edge sum to
\(18-k\), which is odd. The base is bipartite.

The cubic diagonal and triangle expansion give
\(2T=129-k\) at a high vertex. Any mixed edge has at
most six common neighbors (mixed Gram product at most 3
and the edge correction is 2). Thus the number of
triangles entirely inside \(H\) belongs to
\([T-6k,T]\). In a line graph of a bipartite base, the
internal triangle count at edge \(uv\) is
\(\binom{d_u-1}{2}+\binom{d_v-1}{2}\).
The exact table STRUCTURE.json lists the degree pairs
satisfying these conditions.

In particular \(k=1\) would force base degrees 5/12 and
61 internal triangles, so the unique low neighbor
\(x\) shares exactly three high neighbors with the
edge-vertex. In the ordinary line representation
\(e_u+e_v\) of the high roots, count the edges selected
by \(x\) (product 1) at the two endpoints, including
the given edge in both. The counts \(m_{12},m_5\)
sum to 5 and each is positive. Orient base potentials
by keeping the coordinate on odd degree vertices and
negating it on even degree vertices. Across each edge,
the odd minus even potential is 0 or 1. The degree-12
even endpoint has potential \(s\), and its odd
neighbors have potentials \(s\) or \(s+1\), with
\(m_{12}\) of the latter. At the selected degree-five
odd endpoint, exactly \(m_5-1\) additional even
neighbors have potential \(s\), and \(5-m_5\) have
potential \(s+1\). These are distinct from the
first 13 vertices by bipartiteness. There are therefore
17 distinct coordinates, with \(2m_{12}\) exceptions
at \(s+1\), using squared norm at least
\(2m_{12}(17-2m_{12})/17\). This exceeds the low norm
3 for \(m_{12}=2,3,4\). Hence \(m_{12}=1,m_5=4\).

Every base edge at the degree-five endpoint must be
of the 5/12 type, by the exact degree-pair table.
All five have \(k=1\). Four are selected by \(x\) and
have it as unique low neighbor. The fifth has a
different unique low neighbor, which would also
have to select four edges there, impossible. Thus
no high vertex in a generalized-line component has
just one low neighbor. This restriction is independent
of the finite subpartition exclusions above and does
not close the full rank-six spectrum.

## Further restriction: base degrees 8 and 12 are impossible

Write \(G=18I-L=U^TU\) for the norm-two-on-high
frame, and \(S=UU^T\) for its frame operator. The
spectral interpolation identity is \(G^2-7G=B+J\).
If two high vertices have identical vectors in the
\(B\)-frame, their \(B\)-columns coincide. Hence
\(U^T(S-7I)(u_i-u_j)=0\) for their two \(G\)-vectors
\(u_i,u_j\). Since \(U^T\) is injective on the span
of the frame, \(S(u_i-u_j)=7(u_i-u_j)\).

Call the base degrees 1–5 small and 8–12 large as
in the table; each edge joins a small and a large
endpoint. Suppose two adjacent, \(B\)-identical
high vertices share the small endpoint in their line
representation. Their difference in the \(G\)-frame
is \(e_v-e_w\) at two distinct large vertices in the
same bipartition class. The total squared products
of this difference with all high vectors of that
component equal \(d_v+d_w\ge16\), because no base
edge joins \(v\) and \(w\). But the eigenvector
identity gives total squared products over the
whole graph \(7\cdot2=14\), a contradiction.
So identical neighbors of a high vertex must all
share its large endpoint.

A base vertex of degree 8 can only meet degree 3,
with \(k=7\). Its high edge-vertices require at least
\(k+1=8\) identical neighbors but can get at most
seven inside that star. Hence degree 8 is impossible.
At a degree-12 base vertex every edge-vertex must have
an identical neighbor within the star. An adjacent
identical high pair has codegree \(5+1+3=9\), but two
edges sharing the degree-12 base endpoint have ten
common neighbors already in \(H\). So degree 12 is
also impossible.

After removing the first-neighbor-count case and these
degrees, the only remaining degree pairs in an ordinary
line component are \(4,11\) for \(k=3\), \(2,11\) or
\(3,10\) for \(k=5\), and \(1,10\) or \(2,9\) for \(k=7\).
