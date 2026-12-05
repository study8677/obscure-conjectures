# Exact supplemental tests for integral spectra

The [rank-one proof](../2026-12-05-rank-one-quadratic-closure/PROOF.md)
also applies when the two other roots are integral: only their sum,
product, and distinctness are used in the projector formula. The
finite sign assignments and local neighbor tests are unchanged.

For a simple integral eigenvalue (j>0), one extra rank-one step
applies when the vector labels are exactly (-1,0,1) and both signs
are on the same degree class. If a supported vertex has (z) zero
neighbors and (o) opposite-sign neighbors, its eigenvalue equation
gives (z+2o=j). For an adjacent opposite-sign pair (u,v), the
number of common neighbors is at most
[
min(z_u,z_v)+(o_u-1)+(o_v-1)
   =j-2-|o_u-o_v|le j-2.
]
Indeed its common zero neighbors are bounded by the smaller of its
two zero-neighbor counts; common neighbors of either nonzero sign
are bounded by the opposite-neighbor count of the other endpoint
minus the known edge. The rank-one projector fixes the proposed
number of common neighbors of such an edge. If this number is
negative or exceeds (j-2), there are no opposite-sign edges.
Then every nonzero vertex has exactly (j) zero neighbors,
which may exceed either the zero class size or the total degrees
of that class. Also, if the same matrix formula forces zero
common neighbors for opposite-sign nonedges, any nonzero vertex's
zero neighbor is impossible: that zero vertex's eigenvector
equation requires neighbors of both signs. This covers the
remaining exact rank-one certificates in this range.

For a rank-two eigenvalue (j), multiply its spectral projector
by the positive factor that makes the matrix (B) integral, as
in the rank-one case. In the script, if the other roots have
product (P), use the factor (F=n/gcd(n,P)) on their interpolating
numerator and select its sign; (B^2=S B) for
(S=F|(j-alpha)(j-eta)|). Thus (B) is a Gram matrix of row
vectors in a plane. If the two degree-class diagonal values
(a,b) are both positive, there must be a linearly independent
low/high row pair: otherwise any nonzero row of either class
forces both classes onto the same line. Choose such a pair
as a basis; its integer dot product (p) satisfies (p^2<ab).

A further vector with integer dot profile ((s,t)) in this
basis and squared norm (q) must satisfy
(b s^2-2p s t+a t^2=(ab-p^2)q).
Exact Cauchy–Schwarz bounds give finite limits for (s,t), so the
code enumerates every possible profile. For each selected integer
direction ((v,w)), (B^2=SB) gives the moment identity
[
sum (v s+w t)^2 = S(v^2a+2vwp+w^2b).
]
Remove the two compulsory contributions of the chosen pair. The
remaining numbers of each degree class are fixed, so each moment
can be tested using exact bounds, gcd congruences, or a finite
integer sumset. The sumset relaxes any dependencies between
directions and allows repeated profiles, both of which preserve
the necessity of the test. For each candidate, the certificates
supply a failed moment for every possible integer (p).
