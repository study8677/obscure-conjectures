# Order 187: high-rank case remains open

At n=187, degrees 14 and 15 and roots (2,11,17), the rank-eight
projector has scale 135, off=1, and squared lengths 4 and 6.
There are 21 low vectors (counted with multiplicity) and 166 high ones.

For a high vertex the sum of its 15 neighbor deficits is 12.
Distinct high vectors give a deficit of at least 1, and every low
vector gives a deficit of at least 2, so there are at least three
identical high neighbors and each high type occurs at least four times.
All high-high dots are at least -1: otherwise all cross-type edges
would be forced, and the deficits of any high vertex would exceed 12.
All low-high dots are at least -1: if the dot were <=-2 all those
edges would again be forced, and the low vertex would incur deficits
at least 6 from each of at least four high vertices, beyond its budget 8.
Low-low entries are at least -1 directly from the common-neighbor equation.

The diagonal L^3 identity yields odd low-neighbor count for every high
vertex: m3=3927, so 15*(15-1)-(3927-15*16^2)=123. The difference between
this odd quantity and the number of low neighbors is twice the triangle
count at that vertex. Each high vertex therefore has 1, 3, or 5 low
neighbors (at most 6 because each such neighbor costs at least 2).
For a low vertex the analogous parity is even; m3=3270.

These conditions generate projected high-neighborhood profiles if the
low vectors have at most three distinct types. This is a conditional
calculation only. In particular, a low vertex may have a high neighbor
of dot 4, so a low type need not have multiplicity at least seven.
Do not infer a bound beyond order 187 from this branch.

## Distance-three structure

Different high types with dot -1 have exactly 2A common neighbors.
If they were adjacent, the three or more same-type high neighbors of
one endpoint would all be forced adjacent to the other endpoint
because of that common neighbor. The latter would incur at least
four deficits of size seven, beyond 12. Thus such pairs are at
distance at least three. A low-high pair with dot -1 has A common
neighbors. If adjacent, the same argument forces at least four high
neighbors of the same type for the low vertex, costing at least
four deficits of size five, beyond 8. Thus all low-high edges have
nonnegative Gram dot and mixed dot -1 also implies distance >=3.

For any pair at distance exactly three, the identity
L^3=(2+11+17)L^2-(2*11+2*17+11*17)L+2*11*17(I-J/187)
gives exactly two length-three paths between them, because the
off-diagonals of L and L^2 both vanish there. In a connected graph
with these four distinct Laplacian eigenvalues the diameter is at
most three: for vertices at distance >=4, the identity would give
a nonzero L^3 entry even though no walk of length at most three exists.

## Positive semidefinite shift and parity of generalized line components

The entire shift H=17I-L is positive semidefinite of rank 52, with
spectrum 17 (1), 15 (8), 6 (43), 0 (135). On the 166 high vertices
its principal matrix is A_high+2I. Every high vertex has one, three
or five low neighbors, so its internal degree is 14, 12 or 10.
Cameron–Goethals–Seidel–Shult (DOI 10.1016/0021-8693(76)90162-9)
splits connected high components into generalized line graph
components and exceptional components of root rank at most eight.
For an exceptional component with m vertices, trace and trace-square
give 4m² <= 8*(4+14)m, so m<=36.

For a generalized line component use its usual Gram realization by
base-edge roots e_i+e_j and attached cocktail pairs e_i+f_k,e_i-f_k.
Fix the orthonormal realization of its ambient space, and project
each low vector of norm squared 3 onto the span of the component.
That projected vector, written in the same ambient coordinates,
has dot 0 or 1 with each high root. Let p be the sum of the 21 low
projections; its dot with every high root is odd.

If there is a cocktail pair, p_i+p_k and p_i-p_k are both odd at its
stem i; hence p_i and p_k are integers. Propagation by base edges
makes all p_i integral on the connected base. Every base edge ij
now imposes opposite coordinate parity (p_i+p_j odd), so the base
is bipartite. Without any attachments, a connected nonbipartite
base forces every projection to have either all integer coordinates
or all strictly half-integer coordinates, by propagating integer
edge sums around an odd cycle. If there are at least 13 base vertices,
the half-integer case costs at least 13/4 > 3 and is impossible.
The sum p is then again integral, and opposite parity contradicts
nonbipartiteness. Thus a nonbipartite generalized line base can
only occur if it has no cocktail attachments and at most 12 base
vertices. This is a necessary condition; it is not a full exclusion.

### No cocktail attachments

In fact the generalized line components have no attachments. Realize
the entire shift H as a Gram matrix. On the span of all Gram vectors
its frame operator has smallest eigenvalue 6. If a cocktail pair
e_i+f,e_i-f occurred on a high component, the unit vector f belongs
to the high span as half their difference. Its squared projection
energies against high rows sum to 2, since it is orthogonal to every
other high row. Against a low row w, its projection is
(⟨w,e_i+f⟩−⟨w,e_i−f⟩)/2, hence is 0 or ±1/2. A nonzero projection
requires adjacency to exactly one of the two cocktail vertices.
Each high vertex has at most five low neighbors, so at most ten low
rows contribute, for total squared projection energy at most
2+10/4=4.5. This contradicts the frame lower bound 6.
Consequently every nonexceptional component of the high-induced graph
is an ordinary line graph. By the parity argument, its base is
bipartite or has at most 12 vertices.
