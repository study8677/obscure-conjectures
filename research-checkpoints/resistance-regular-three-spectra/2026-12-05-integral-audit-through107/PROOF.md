# Order 105: rank-two high-basis certificate

For the smallest eigenvalue 3, the scaled rank-two Gram matrix
has low and high squared norms 8 and 26, with scale 1275, so its
row vectors (v_i) satisfy (sum_i v_i v_i^{mathsf T}=1275 I).
There are 10 low and 95 high rows. The highs span the plane:
otherwise a unit vector perpendicular to their span would have
squared energy at most (10cdot8=80<1275). Fix a maximum-volume
basis of two high rows. Its Gram matrix has diagonal 26
and integer off-diagonal (p) with (|p|<26). Every other high
row has both basis coefficients of absolute value at most one,
by comparing the determinants of the bases obtained by substitution.

For each (p), enumerate the profile ((s,t)) of integer pairings
with the basis. For a row of squared norm (q) it obeys
[
26(s^2+t^2)-2pst=(26^2-p^2)q.
]
The profile is bounded by Cauchy–Schwarz and, for highs, the
basis-coordinate constraint just proved. The
[determinant square-class test](../2026-12-05-integral-audit-through104/PROOF.md)
is also necessary. For each proposed pair we compute its exact
Gram product using the basis inverse, then require the corresponding
common-neighbor condition to be possible, using the formula in
the [rank-one repair](../2026-12-05-rank-one-quadratic-closure/PROOF.md).
Distinct occupied optional profile types therefore lie in one
of the finitely enumerated maximal compatible sets. Each basis
type is compulsory, and we allow further copies of a type only
when its pair condition with itself permits this.

For each such set, remove the contributions of the two basis
rows. Its remaining counts must satisfy two color totals, two
zero first moments, and the three second moments (1275G).
The exact rational row reduction rejects inconsistent systems,
and for a pivot affine expression it also tests integer
divisibility. After clearing denominators, the gcd of the
denominator and free-variable coefficients must divide
the constant. Failure rules out all integer counts without
enumerating the free variables.

All maximal compatible sets are rejected by these rules.
For example, the (p=-1) set's count at low profile ((-4,14))
equals (2t_0-2t_2+4/3) for integer free populations (t_0,t_2).
That exact contradiction is checked by the accompanying Lean
lemma. The candidate-specific enumerator and full list of
exact decisions are included for independent replay.
