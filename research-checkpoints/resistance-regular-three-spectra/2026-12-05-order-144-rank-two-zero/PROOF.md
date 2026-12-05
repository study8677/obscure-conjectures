# Two zero-support rank-two spectra at order 144

The two cases have degrees and spectra:
- 11/14, roots ((1,9,16)) with multiplicities ((2,62,79));
- 33/34, roots ((8,24,36)) with multiplicities ((2,19,122)).

For degrees (d<e), the trace gives high-vertex counts (H=80,112).
Write the positive roots (j<a<b) with rank two at (j), and put
[
 B=(L-aI)(L-bI)-(ab/144)J=S E_j,qquad S=(j-a)(j-b).
]
This is a positive semidefinite integral Gram matrix. The diagonal
is (0) on low vertices and (q=3,8), respectively, on high
vertices; (S=120,448). Hence the low Gram rows are zero and the
(H) high vectors sum to zero because (Bmathbf1=0).

Take any basis of two high vectors and, if necessary, negate one
basis vector for coordinate purposes. The basis has Gram matrix
(left(egin{smallmatrix}q&p\p&qend{smallmatrix}ight))
with integer (0le p<q). If (Delta=q^2-p^2), the part of
(Delta) coprime to (S) after removing all prime factors
dividing (S) must be a square: the lattice-basis determinant
argument in the [order-135 audit](../2026-12-05-integral-audit-through135/PROOF.md)
applies unchanged in rank two. Therefore (p) belongs to
({0,1,2}) for (q=3) or ({0,1,6}) for (q=8).

Every high row is determined by its integer product profile
((s,t)) with the basis, (|s|,|t|le q), satisfying
(q(s^2+t^2)-2pst=qDelta). Pair each profile with its negative;
these two signs have the same second moment. For direction masses
(m_{s,t}) summing to (H), the tight frame requires
[
 sum m_{s,t}s^2=S q,quad
 sum m_{s,t}st=S p,quad
 sum m_{s,t}t^2=S q .
]
The certificate lists every solution among nonnegative integer
direction masses. For (q=3,p=1,2) and (q=8,p=1) there are
none. For (q=8,p=6), every solution gives positive mass to
both directions ((1,6)) and ((6,1)), whose mutual Gram product
would be (-9/2) up to sign. This violates integrality of (B).

The remaining case (p=0) in each spectrum uses only the two
orthogonal coordinate directions with equal mass. Since the
vectors sum to zero, each sign occurs (H/4=20,28) times.
For antipodal high rows the Gram product is (-q). Their
common-neighbor count is
[
 -q+ab/144+(2e-a-b)A_{uv}.
]
At (A_{uv}=0) this is negative in both cases, so all edges
between the two signs of a direction are compulsory. Two
distinct high rows in one sign have at least (H/4) common
neighbors in the opposite sign. But for two rows in the same
sign the product is (q), and the common-neighbor count is
at most (q+ab/144+(2e-a-b)), namely 7 and 22. These are
below 20 and 28. Both spectra are excluded.
