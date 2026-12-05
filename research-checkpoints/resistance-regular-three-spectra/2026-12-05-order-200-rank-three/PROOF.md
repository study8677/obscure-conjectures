# The degree-27/28 rank-three spectrum at order 200 is impossible

Suppose a simple connected graph has degrees 27 and 28 and
Laplacian spectrum \(0^1,6^3,20^{43},30^{153}\). By the
degree trace there are 132 low vertices (degree 27) and 68
high vertices (degree 28). The Gram matrix
\[
 B=(L-20I)(L-30I)-3J=336E_6
\]
has rank three and squared vector norms 3 and 9 on low
and high vertices, respectively. Its vectors sum to zero,
and its frame operator is 336I. For distinct vertices,
\[
 |N(i)\cap N(j)|=B_{ij}+3+(d_i+d_j-50)A_{ij}.
\]
In particular the three product floors are -7, -8, -9.
If two profiles have product below -3, all pairs between
them are edges. Their products must be integers.

The [order-200 structural proof](../2026-12-05-order-200-rank-five/PROOF.md)
shows from the spectral roots and degree set that
\(2\le k\le12\) at each high vertex, with \(k\) the number of
low neighbors. No use is made of the multiplicity of 6 or the
populations in that part of the argument: it uses the parity
identity, the diagonal of \(LB=6B\), the triangle and codegree
bounds, and the uniform exclusion of a degree-28 vertex in
the high induced graph by both the generalized-line and
exceptional cases. Every high vertex is in \(225-k/2\)
triangles, and the mixed-edge codegree is at most 13.

## Finite basis and profile reductions

Cauchy–Binet gives total three-element basis determinant weight
\(336^3\). Choose a maximum determinant basis over all vertices;
its determinant is at least \(\lceil336^3/\binom{200}{3}\rceil=29\).
Use the [canonical Gram and codeword completeness proof](../2026-12-05-order-198-rank-six-last-one-low/PROOF.md)
with no type restriction on replacement of a basis vector. Each
basis profile is required to occur at least once; no higher
mandatory population is used.

The cap ledger excludes 129 of the 334 enumerated basis rows.
For 202 retained rows, the original linear projection, moment,
or neighborhood certificates suffice. The added local bounds
\(2\le k\le12\) suffice for one more row. The two remaining
rows are reduced as follows.

A set of additional profiles of positive multiplicity must form
a clique for pair-integrality and the stated product floors.
The verifier independently enumerates every maximal clique and
checks the supplied exact contradictions wherever a clique is
rejected. Each of the two rows has just one clique not ruled out
by this step. Within that clique, condition successively on
presence of each additional high profile. Every profile so
considered comes with a contradiction, except one explicitly
listed fourth profile in the first row. These sharp linear systems
include the neighbor equations for the hypothesized present
profiles, and the following necessary deficit bounds on their
forced neighbors: the sum of \(q-B_{ij}\) over all neighbors of
a profile of norm squared \(q\) is \(6q\). A mixed edge at a
high vertex uses at least 4 of this budget, so the total
deficit from forced high neighbors is at most 46. For the
orthogonal row, a final certificate excludes having only the
three basis high profiles. For the other row, a final
certificate excludes absence of the fourth high profile,
so all four high profiles are present. The exact checked
Gram products between them are all -3.

## The four high classes require too many low vertices

For a high vertex let \(c\) count high neighbors of a different
profile. Same-profile high edges have codegree at most 18,
different-profile high edges have codegree 6, and mixed edges
have codegree at most 13. Summing edge codegrees gives
\[
 450-k=2T \le 18(28-k-c)+6c+13k
           =504-5k-12c.
\]
Since \(k\ge2\), this gives \(c\le3\). If \(uv\) were an
edge between distinct high profiles, each high neighbor \(w\)
of \(u\) of the same profile as \(u\) would also neighbor
\(v\): otherwise the nonedge \(wv\) would have the common
neighbor \(u\) despite its zero codegree. There are at least
\(28-12-3=13\) such vertices \(w\), contradicting codegree 6
of \(uv\). So there are no edges between the four high classes.

Each of the four classes has at least 17 vertices because the
minimum degree within the high graph is 16. There are exactly
68 high vertices, so each class is a clique on 17 vertices and
each high vertex has 12 low neighbors. A low vertex cannot
meet two high classes, since this would give common neighbors
to a high nonedge of product -3. Within a class each high pair
has total codegree 18 and 15 high common neighbors, so exactly
three low common neighbors. If \(s_z\) counts the neighbors in
one class of a low vertex \(z\) meeting it, then
\[
 \sum_z s_z=17\cdot12=204,\qquad
 \sum_z\binom{s_z}{2}=3\binom{17}{2}=408,\qquad
 \sum_z s_z^2=1020.
\]
Cauchy–Schwarz requires at least \(\lceil204^2/1020\rceil=41\)
low vertices meeting each class. Their four disjoint sets
would contain at least 164 low vertices, a contradiction.
