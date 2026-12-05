# Exact exclusion of the order-128 spectrum (8,36,48)

Suppose a simple graph on 128 vertices has degrees 45 and 46 and
combinatorial Laplacian spectrum (0^1,8^1,36^{19},48^{107}).
No resistance hypothesis is needed once this spectrum and the degrees
are fixed. The trace forces exactly 68 high (degree 46) vertices and
60 low (degree 45) vertices.

Let (A,D,L=D-A) be the adjacency, diagonal degree, and Laplacian
matrices, and (J) the all-ones matrix. The spectral theorem gives
((L-36I)(L-48I)=(27/2)J+1120E_8), with (E_8) the orthogonal
projector for eigenvalue 8. Its diagonal follows using
((L^2)_{ii}=d_i^2+d_i): (1120(E_8)_{ii}=9/2) at low vertices and
(25/2) at high vertices. Thus (E_8=xx^T/2240) with (x_i=pm3)
at low vertices and (x_i=pm5) at high vertices. We have
(sum_i x_i=0) and (Ax=(D-8I)x).

Set (G=48I-L). The identities above yield
[
G^2=12G+(27/2)J+xx^T/2,qquad
P=G-(3/8)J-xx^T/56=12E_{36}succeq0.
]
At distinct high vertices (i,j), the entry of (G^2) is
(4A_{ij}+|N(i)cap N(j)|). Consequently
[
|N(i)cap N(j)|=8A_{ij}+(27+x_i x_j)/2.
]

## No edge joins high vertices with opposite signs

Otherwise let such an edge join (a,b) with (x_a=5,x_b=-5).
Represent (P) as a Gram matrix of vectors (p_i). Then
(|p_a-p_b|^2=3/14) and (|p_j|^2=33/28) for every high
vertex (j). For another high (j),
[
|langle p_a-p_b,p_jangle|
=|A_{aj}-A_{bj}-5x_j/28|.
]
By Cauchy–Schwarz the square is at most (99/392).
Among the three integral differences (-1,0,1), this forces the
difference to be (+1) if (x_j=5), and (-1) if (x_j=-5).
In particular there are no common high neighbors. Across the two
neighborhoods there are (66+2=68) high incidences: one per other
high vertex and the two incidences of edge (ab). Thus there are
(92-68=24) low incidences. There are exactly nine common neighbors
by the identity, all low, so there are six low vertices adjacent
to exactly one endpoint.

Now ((Ax)_a-(Ax)_b=380) by the eigenvector equation. The other
66 high vertices contribute (330), and (a,b) themselves
contribute (-10). The six exclusive low neighbors contribute
at most (18). This would give at most (338), a contradiction.

## The larger high sign class cannot contain a nonedge

Reverse all signs if needed so that (h), the number of positive
high vertices, is at least 34. Let (ell) count positive low
vertices. Since (x) sums to zero, (3ell+5h=260), so both
high sign classes are nonempty. For any high vertex let (z)
be its number of same-sign high neighbors, (s) its number of
same-sign low neighbors and (w) its number of opposite-sign
low neighbors. Since there are no opposite-sign high edges,
the degree and eigenvector equations give
[
z+s+w=46,quad 5z+3s-3w=190,quad
z=26+3w,quad s=20-4w.
]
Each high sign class thus has size at least 27. With the balance
equation this leaves ((h,ell)=(34,30),(37,25),(40,20)).

If two positive high vertices (i,j) are nonadjacent, they have
exactly 26 common neighbors. Write (W=w_i+w_j). Within the other
(h-2) positive high vertices they have at least
(z_i+z_j-(h-2)=54+3W-h) common neighbors. Within the positive low
vertices they have at least (s_i+s_j-ell=40-4W-ell) more
(the bound remains valid when this second expression is negative).
The two pools are disjoint. It follows that
[
Wle (h-28)/3,qquad Wge68-h-ell .
]
For the three possibilities the upper bounds are 2, 3, 4 and the
lower bounds are 4, 6, 8, respectively. There can be no such
nonedge. But in a positive high clique (z=h-1) is a multiple of
three, whereas (z=26+3wequiv2pmod3). This contradiction
excludes the spectrum.

# The three remaining rank-three cases

The exact ledgers are RANK_THREE_128.json, RANK_THREE_132.json and
RANK_THREE_135.json. This section gives the coverage justification.
Let the simple three-valued positive spectrum have a distinguished
eigenvalue (j) of multiplicity three and other values (a,b). In
each listed case (j<a<b) and (ab/n) is integral. The integer
Gram matrix
[
  B=(L-aI)(L-bI)-(ab/n)J=S E_j,qquad S=(j-a)(j-b),
]
has rank three. The low/high squared norms and scale are
((3,7;240),(7,11;468),(8,11;494)), respectively. The low
rows have total squared norm (132,56,8), respectively, less than
(S). The high rows therefore span the three-dimensional image:
otherwise a unit direction orthogonal to them would receive the
whole tight-frame energy (S) from the low rows alone.

Take a maximum-volume triple of high rows. Every high row has
coordinates of absolute value at most one in this basis by a
column replacement determinant. The generator enumerates all
positive definite high Gram triples, modulo basis permutations.
Every inter-row product is constrained by the exact off-diagonal
identity
[
  B_{uv}=|N(u)cap N(v)|+(a+b-d_u-d_v)A_{uv}-ab/n
]
and the upper and lower cardinality bounds for two neighborhoods
after removing (u,v).

The determinant square-class test is necessary. The row vectors
generate a lattice: in a rational coordinate basis the integral
inner products and invertible integral basis Gram matrix place
all coordinates in a fixed rational lattice. In a lattice basis,
let (C) be its integral Gram matrix and (R) the column matrix
of all row-vector coordinates. The tight frame says (RR^TC=SI),
so (det C) divides (S^3). The selected Gram determinant is
(det C) times an integer square, hence its factor coprime to
(S), after stripping all primes dividing (S), is a square.

For each remaining Gram matrix (G), a row with squared norm
(q) and integer vector of products (w) has
(w^T operatorname{adj}(G)w=qdet G). Cauchy–Schwarz bounds each
product, and only high profiles have the volume-coordinate
constraint. Basis profiles are included even when the pair test
for a distinct row would disallow the same vector. Thus the
enumeration never rejects a physical row on that account.

The three basis vectors are mandatory. For each tested integer
direction (t) the other rows' squared products with the
direction must sum to
[
 S t^TGt-sum_{i=1}^3(t^TG_{ullet i})^2 .
]
The smallest and largest possible products in each degree class
give interval bounds on this sum. Subtracting all the class
minima gives a necessary congruence modulo the gcd of their
within-class differences. Each ledger rejects every candidate
triple by a square-class failure, an empty profile class, a
moment interval failure or a moment congruence failure. No
rational solver or coupled enumeration was needed.
