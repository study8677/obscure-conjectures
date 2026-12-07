# Every petal component in the order-325 rows has rank at most nine

This is a component-rank bound for the two order-325 spectral rows,
not an exclusion of either complete row. Use the ordinary
[signed incidence description with petals](../2026-12-07-order-324-42-43-petal-rank-bound/PROOF.md)
and the [order-325 frame](../2026-12-07-order-325-balanced-trace-budget/PROOF.md).
The high norm squared is two, the low norm squared is three, and
the least positive eigenvalue of the full vertex Gram matrix Q is nine.

A petal has two high roots e_u+e_j and e_u−e_j, with owner u
and a private axis j. The base roots are e_i+e_l on its edges.
These roots span the coordinate space: a petal spans both its owner
and private axis, and the connected base edges then propagate the
span to every base site and the other private axes.

## Lower bound from the petal pair

Every low projection into the component is integral or strictly
half-integral at every site. Indeed its two evaluations at a petal
force the owner and private coordinate both integral or both
strictly half-integral. The bit evaluations along connected base
edges and the remaining petals propagate the same alternative.
Fix one petal. Its two high vertices are nonadjacent twins within
the high-induced graph. For their index difference z the full Gram
action is Qz=2z+w, with w supported on the lows and giving the
adjacency-bit differences. These are zero on each integral low
and ±1 on each half-integral low, since twice its private coordinate
is simultaneously an integer of the appropriate parity and in
{−1,0,1}. If L_half counts the half-integral lows, then
zᵀQz=4 and zᵀQ²z=8+L_half. The matrix Q²−9Q is positive semidefinite,
so L_half≥28.

## Upper bound using the fixed sign at the owner

Ranks above twelve cannot accommodate even one half-integral low,
whose squared projected norm is at least one fourth of the rank.
In ranks ten through twelve each coordinate of such a low is exactly
±1/2: one larger coordinate would raise its squared projected norm
by at least two, above three. In all three ranks the chosen owner's
coordinate has sign +, since a negative sign at the owner together
with a private coordinate ±1/2 would give a −1 evaluation at one
of the two roots.

At rank twelve a half-integral low is already a complete scaled
sign vector. At rank eleven its residual perpendicular to the
component has squared norm 1/4. For any pair of these lows the
projected inner product is an odd multiple of 1/4. Their full
inner product is integral, so Cauchy–Schwarz forces their residual
dot to be ±1/4. In particular all residuals are collinear and
are ±1/2 times the same unit vector. Appending that coordinate
gives complete length-twelve scaled sign vectors also at rank eleven.

At rank ten each residual has squared norm 1/2. For two projected
sign patterns let d be their Hamming distance. Their inner product
is 5/2−d/2, so if d is even the residual dot must be ±1/2, while
if d is odd it must be zero (use its absolute bound 1/2 and that
the full dot is integral). Partition by the parity of the number
of negative projected coordinates. Within each parity class,
residuals lie on one line by equality in Cauchy–Schwarz; if both
classes are present those two lines are orthogonal. In a new
two-dimensional space, take the two lines in the directions
(1,1) and (1,−1). Represent the unit directions by (1,1)/√2 and
(1,−1)/√2, so a residual of length 1/√2 has both coordinates
±1/2. If only one class is present use either line. This isometry
preserves all full inner products and again completes the patterns
to length-twelve scaled sign vectors.


Distinct full lows have dot zero or one; hence the corresponding
distinct sign vectors differ in six or four places. Delete the
fixed positive owner coordinate to obtain an eleven-bit code with
these same pair distances. If h is its size and N₄,N₆ are the
ordered distinct pair counts, the nonnegative degree-two and
degree-three character-sum squares give
55h−N₄−5N₆≥0 and 165h−11N₄+5N₆≥0. For degree j these follow by
summing the square of the sum of the coordinate characters over
all j-subsets, then using the coefficient
Σ_i (−1)^i binom(d,i)binom(11−d,j−i) for distance d.
The exact Python checker recomputes the coefficients.

Four times the first inequality plus the second gives
385h−15(N₄+N₆)≥0. But N₄+N₆=h(h−1); for h≥28 its product
with 15 is at least 405h, a contradiction. Thus ranks ten through
twelve are excluded along with all ranks above twelve.
