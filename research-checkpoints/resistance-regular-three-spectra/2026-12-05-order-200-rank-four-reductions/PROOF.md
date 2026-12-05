# Restrictions on the last order-200 rank-four spectrum

Here the assumed degrees are 27 and 28, with 76 low and 124 high
vertices, and the roots are 6, 20, 30 with multiplicities 4, 35, 160.
The [structural bounds in the rank-five checkpoint](../2026-12-05-order-200-rank-five/PROOF.md)
which do not use the populations give even \(2\le k\le12\) for
the number of low neighbors of a high vertex. In particular, in the
generalized line case every high vertex has at least four low
neighbors: \(k=0,2\) were excluded without counting vertices.

As there, write \(H\) for the high induced graph. Its minimum degree
is 16, every high nonedge has codegree at most 12, and the high edge
codegree is at most 18. In a generalized line component an attachment
host has weight at most 14 by its opposite attachment pair. An
attachment vertex would then have degree at most 12 in \(H\), so
there are no attachments; all the components of this kind are
ordinary line graphs. The base degrees are at most 20 by the high
edge codegree bound.

In fact a base vertex of degree 20 is impossible. Its 20 edge-vertices
have at least four low neighbors each. Every pair of them shares 18
high neighbors in the star, so two such edge-vertices cannot share
a low neighbor. The 20 disjoint low-neighbor sets would require at
least 80 low vertices, but there are only 76.

A high vertex with \(k=4\) would have internal degree 24, so the
endpoint weights of its base edge sum to 26. Its total triangle
count is 223, and at most \(4\cdot13=52\) triangles use a low
neighbor. The upper bound from the two endpoint stars and common
base neighbors, checked in the certificate, permits only weights
6/20 and 7/19 at internal count at least 171. The first pair
contains the already excluded degree 20. In the second pair
a common base neighbor would have degree at most 7, since all
edges at the degree-19 endpoint have weight sum at most 26
(they have \(k\ge4\)). The edge from such a common neighbor
to the degree-7 endpoint would have line degree at most 12,
contradicting the minimum 16. Without common base neighbors the
triangle upper bound is 168, also a contradiction.

Thus in a generalized line component no high vertex has \(k\le4\).
For an exceptional component, the same norm-\(20/3\) dual slice
enumeration used in the rank-five proof shows that induced degree
at least 24 is possible only in the norm-two E8 slice, with at most
28 permitted roots. At most three such components fit in the total
orthogonal projection squared norm of \(20/3\). At most 84 high
vertices can have \(k\le4\), so at least 40 high vertices have
\(k\ge6\).

## Finite witness ledger

The frame calculation and integer codeword conditions are the same
as in the [rank-three proof](../2026-12-05-order-200-rank-three/PROOF.md),
now in dimension four. The additional basis witnesses are of two
types: the exact local bounds \(2\le k\le12\) produce a Farkas
contradiction, or every maximal clique of the pair-integral profiles
has its own such contradiction. The checker reconstructs the
systems, independently generates all maximal cliques in each
enumerated case, and checks every supplied dual certificate.
The selected basis rows are located in the generated retained
stream, not supplied by the ledger. This is a partial exclusion,
not an assertion that all retained basis rows have been eliminated.
