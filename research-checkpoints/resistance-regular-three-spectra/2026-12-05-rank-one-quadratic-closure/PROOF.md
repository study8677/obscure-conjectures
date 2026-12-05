# Rank-one exclusion for corrected quadratic spectra

Let (j) be the integral eigenvalue with multiplicity one, and let
(alpha,eta) be the other two positive roots, with sum (A)
and product (B). By spectral interpolation the matrix
[
M=operatorname{sgn}((j-alpha)(j-eta))
       ig(n L^2-n A L+n B I-BJig)
]
is a nonzero positive multiple of the orthogonal projector at (j).
It is positive semidefinite, has rank one, has integer entries, and
its row sums are zero. Write its diagonal values at the two degree
classes as (p,q). Necessarily (p,qge0) and they cannot both be
zero. If both are positive, (pq) must be an integer square: for
vertices in the two classes, (M_{uv}^2=M_{uu}M_{vv}=pq).
This excludes the nonsquare cases.

A nonzero vector spanning the image can be rescaled to have absolute
entries (a,b) on the two degree classes, respectively. If (p,q>0),
one may take the coprime integers proportional to
((p,sqrt{pq})), because their ratio is (sqrt p:sqrt q).
If one diagonal is zero, use absolute entries zero there and one
on the other class. An actual graph then specifies one of the
finite sign-count choices used in the exact script. The image
vector is orthogonal to constants and satisfies (Lx=jx).

For a distinct pair (u,v), write (e_{uv}in{0,1}) for its
adjacency and (c_{uv}) for its number of common neighbors.
The Laplacian square has entry (c_{uv}-(d_u+d_v)e_{uv}), so
[
(operatorname{sgn}((j-alpha)(j-eta)) M_{uv}+B)/n
 =c_{uv}+(A-d_u-d_v)e_{uv}.
]
The rank-one sign choice fixes (M_{uv}) as the signed integer
square root of the diagonal product, and thus enforces both
divisibility and a proposed value of (c_{uv}) for each
adjacency choice. The possible common-neighbor counts lie between
(max(0,d_u+d_v-2e_{uv}-(n-2))) and
(min(d_u,d_v)-e_{uv}), by considering the neighbor sets with
the endpoints removed. The script then tests, for each occupied
type, whether any local neighbor counts obey the permitted pair
adjacencies, class capacities, degree, and eigenvector equation
(sum_{vsim u}x_v=(d_u-j)x_u). Failing this test is a necessary
contradiction, not an assumption of graph existence.

The remaining signed choices have three occupied labels
(-a,a,b) with (0<a<b), possibly after globally changing signs,
and (a+b>ja). For a bottom vertex (-a), its deficit equation
is
[
2a,m+(a+b)t=ja
]
where (m,t) count middle and top neighbors. Since both counts
are nonnegative, this forces (t=0) and (m=j/2). Every bottom
vertex thus consumes exactly (j/2) distinct bottom-to-middle
edges. If (j) is odd or their total exceeds all middle degrees
combined, there is no graph. This is the bottom-capacity test.

For the other remaining signed choices, the projector formula
forces zero common neighbors between bottom and top vertices:
they are nonadjacent, and the numerator shown above is zero.
Each middle vertex must touch a bottom vertex, because its
eigenvalue deficit (ja>0) cannot come from middle or top
neighbors. Each top vertex must touch a middle vertex, since
it has no bottom neighbor and its eigenvalue deficit (jb>0)
cannot come from top neighbors. The middle vertex on such an
edge is then a common neighbor of a bottom and a top vertex,
a contradiction. Lean checks the scalar and common-neighbor
implications; the candidate-specific integer checks are replayed
independently from the exact enumeration outputs.
