# No degree-27/28 graph with spectrum 0, 6, 20, 30 of ranks 1, 4, 35, 160

The trace gives 76 degree-27 and 124 degree-28 vertices. As in
the [rank-three proof](../2026-12-05-order-200-rank-three/PROOF.md),
\(B=(L-20I)(L-30I)-3J=336E_6\) gives an integral rank-four
frame with low and high squared norms 3 and 9. It is centered
and its frame operator is 336I. The previous
[structural argument](../2026-12-05-order-200-rank-five/PROOF.md)
shows every high has \(2\le k\le12\) low neighbors and
\(225-k/2\) triangles; this part of the proof uses the degree
set, roots and order, not the multiplicities. The pair codegree
is \(B_{ij}+3+(d_i+d_j-50)A_{ij}\), so profile products must
be integers with floors -7, -8, -9, respectively.

## Completeness of the basis and certificate chain

In determinant-weighted sampling of four-element bases,
the expected number of low rows is \(76\cdot3/336\), by the
[same Cauchy–Binet argument](../2026-12-05-order-198-rank-six-last-one-low/PROOF.md).
Thus the weight of all-high bases is at least
\(336^3(336-228)\), and division by \(\binom{124}{4}\)
and upward rounding gives the determinant bound checked in the
replay. Choosing a maximum-determinant all-high basis justifies
the coordinate replacement filters. All pool vectors are tested
using their exact integer products with that basis.

Of the 15,952 basis Gram rows, 2,315 fail capped projection.
Of the rest, 13,609 have direct moment or neighborhood
contradictions. Thirteen more are excluded using
\(2\le k\le12\), and eight by testing all maximal cliques
of pair-compatible additional profiles. A profile clique is
necessary because each used pair must have an integral product
at least its type-specific floor. The checker independently
builds the compatibility graph and enumerates its maximal cliques.

For the last seven basis rows the verifier also generates every
type-preserving Gram automorphism of the four basis indices.
Such a permutation sends each codeword to its permuted coordinate
tuple and gives a bijection of the allowed pool. It preserves
norms, all pair products, the frame identities, and the vertex
and neighborhood constraints. Maximal cliques related by such
a permutation are equivalent; the verifier independently
exhausts these orbits and checks a contradiction for a
representative of each. A reduced-coordinate certificate may
delete all profiles outside the selected clique; their
population must be zero. If an additional profile is present,
all pairs with product below -3 are edges, and their contribution
to the deficit \(q-B_{ij}\) at a norm-squared-\(q\) vertex
cannot exceed \(6q\), by \(LB=6B\).
The forced high neighbors of a high vertex can spend at most
46 of its 54 deficit, since at least two mixed edges cost at
least four each. The verifier uses these necessary inequalities
and exact Farkas contradictions to certify several additional
profiles absent before testing the remaining profile set.

## The final isolation certificate

The last support case has at most five high profiles: the four
basis profiles and an optional fifth. The verifier checks from
the input Gram matrix that every product between distinct
profiles is at most -1, and that the optional fifth has product
-3 with each of the four basis profiles.

If a high vertex has \(c\) high neighbors of different profile,
the high codegree bound on that kind of edge is at most 8;
same-profile high edges have codegree at most 18 and mixed
edges at most 13. Therefore
\[
 450-k=2T\le18(28-k-c)+8c+13k=504-5k-10c.
\]
Using \(k\ge2\) gives \(c\le4\). If an edge joins profiles
of product -3, every same-profile high neighbor of its first
vertex must neighbor the second, because otherwise the
corresponding high nonedge would have a common neighbor
despite product -3. There are at least \(28-12-4=12\)
such high neighbors, but the edge codegree at product -3
is 6. Thus there are no such edges. In particular the fifth
profile, if present, has all its high neighbors in its own
class. The high minimum degree is 16, so that class has at
least 17 vertices.

The exact verifier now checks two integer Farkas contradictions,
one with the optional profile absent and one with at least 17
copies, using the proved nonadjacencies in the neighborhood
constraints. This exhausts the last orbit. Each of the 15,952
eligible basis rows is excluded; the assumed spectrum is impossible.
