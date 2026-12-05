# Further integral-spectrum exclusions for orders 88 through 104

The first two tests are the [rank-one and rank-two projector tests
through order 87](../2026-12-05-integral-audit-through87/PROOF.md).
We use three additional exact reductions.

## Determinant square class

Write the scaled positive projector as a Gram matrix of vectors
(v_i) in its real image, with (sum_i v_i v_i^{mathsf T}=SI).
The integer span of the (v_i) is a full-rank lattice: relative to
any independent row basis, its coordinates lie in the image of
integer vectors under the rational inverse of the integral Gram
matrix of that basis. Let (U) be a lattice basis and
(G_L=U^{mathsf T}U). With (v_i=Uz_i), the (z_i) are integer
vectors, and
(sum_i z_i z_i^{mathsf T}=S G_L^{-1}) has integer entries.
The determinant identity implies (det G_Lmid S^{operatorname{rank}}).
Any candidate row basis spans a sublattice of finite integer index,
so its Gram determinant is (det G_L) times the square of that
index. Thus, after removing all prime factors dividing (S),
the remaining part of a proposed Gram determinant must be a square.

## Coupled rank-two moments

The norm equation bounds possible integral profiles in an
independent two-row basis as described in the earlier audit.
For any two profiles their Gram product is determined by the inverse
basis Gram matrix. A noninteger product is impossible. An integer
product must agree with the required number of common neighbors
for at least one adjacency choice, using the same pair formula as
in the [rank-one repair](../2026-12-05-rank-one-quadratic-closure/PROOF.md).
In particular, when profiles (v) and (-v) cannot co-occur,
one sign per such pair suffices, even if its count is zero.
For a chosen orientation, the scripts impose the degree populations,
zero first moments, and the three entries of the exact second-moment
matrix (SG). Rational elimination rejects inconsistent systems
and unique solutions with noninteger, negative, or missing basis
counts. A free solution or an orientation still satisfying the
relaxed constraints is not rejected by this step.

When the rank-two projector vanishes on one degree class, an
independent basis must lie in the other class. Use its common
squared norm (q) for both diagonals of the basis, and constrain
the total count to that one class. This restores the ordinary
one-coordinate moment bound and gcd test without assuming a
mixed-color basis. All other rows have zero contribution.
The order-96 case with zero low diagonal is excluded this way.

## Order 99: rank-three basis and coupled moments

The remaining order-99 candidate has degrees 15 and 16, spectrum
(3,11,18), and multiplicity 3 at the smallest root. The scaled
Gram matrix has low/high squared norms 1 and 4, scale (S=120),
and 12 low and 87 high rows. The highs must span rank three:
otherwise projection onto a unit vector normal to them would
require 120 squared energy, whereas the lows have at most 12.

Choose a maximum-volume basis of three high rows. Its basis
pairings are integers in ([-3,3]), up to permutation, and its
Gram matrix is positive definite. For any other high row its
coordinates relative to this basis have absolute value at most one,
by the determinant ratio upon replacing each basis row. The exact
enumerator combines this with Cauchy–Schwarz, the adjugate norm
equation, and the possible pair relations to each basis vertex.
The computation rejects 18 positive definite canonical pairings
by square class and 45 by no possible low profile. One basis remains:
[
G=egin{pmatrix}4&-3&-3\-3&4&2\-3&2&4end{pmatrix}.
]
For its seven opposite profile pairs, their total populations must
satisfy the two color totals and six second-moment equations.
They do not depend on the signs. Exact elimination gives, in the
order printed by the certificate, populations
[
(2t-108,;120-2t,;47,;t,;20-t,;20-t,;t).
]
The first and fifth cannot simultaneously be nonnegative. The
moment equations and their contradiction are also checked in Lean;
the graph-to-Gram reduction and finite profile enumeration are
separate exact arguments and replays.
