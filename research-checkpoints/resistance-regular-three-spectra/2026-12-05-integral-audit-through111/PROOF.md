# The three remaining order-108 spectra

The exact integral root and degree enumerators, followed by the
previous rank-one and rank-two tests, leave three cases among
orders 108–111. All three are at order 108. The complete spectrum
and degree data are recorded in `RANK_HIGH_INPUTS.txt`.

## The two rank-three cases

For degrees 15 and 16 with multiplicity 3 at root 2, the
scaled Gram norms are 4 and 6 with scale 160. The 24 degree-16
rows have total squared norm 144, less than 160; hence the
degree-15 rows span the full projection image. We swap the
two color labels when applying the
[rank-three maximum-volume basis test](../2026-12-05-integral-audit-through104/PROOF.md).
For degrees 21 and 22 with positive roots 2,18,24 and multiplicity 3
at root 2, the norms are 8 and 10 with scale 352; the 12
degree-21 rows have total squared norm 96, so the degree-22 rows
span rank three. In each orientation the script checks every
candidate basis and finds no surviving moment profile.

## The rank-four case

This case has degrees 15 and 16, positive roots 2,12,18, and
multiplicities 4,23,80. Its rank-four scaled Gram matrix has
norms 4 and 6, scale 160, and class sizes 4 and 104.
Let (L_0=sum_{mathrm{low}} uu^{mathsf T}) and
(H_0=sum_{mathrm{high}} uu^{mathsf T}) in the four-dimensional
image. Then (H_0=160I-L_0), (operatorname{tr}L_0=16), and
(H_0) is positive definite. Choose an all-high basis with
maximum volume. By Cauchy–Binet, its Gram determinant is at
least the average of the Gram determinants over all
(inom{104}{4}) four-high subsets (dependent subsets contribute
zero). If (t_i) are the eigenvalues of (L_0), each
(0le t_i/160<1). Induction using
((1-a)(1-b)ge1-a-b) gives
[
det(H_0)=160^4prod_i(1-t_i/160)
          ge160^3(160-16).
]
This gives the generator's integer lower bound (129) on
the selected basis determinant.

The minimum off-diagonal Gram entries for low/low, low/high,
and high/high pairs are −2, −3, −4, respectively: for distinct
vertices the entry is the common-neighbor count minus 2,
plus ((30-d_u-d_v)) if they are adjacent. Together with the
[determinant square-class necessity](../2026-12-05-integral-audit-through104/PROOF.md),
the basis constraints and the exact projector norm equation,
the generator yields 2,099 bases having admissible profiles.
Maximum volume bounds every high profile's basis coefficients
by one in absolute value. The low profiles instead need only
satisfy the norm and pair bounds in the generator.

Separate exact integer moments exclude 420. Each of the 1,679
remaining rows is excluded by a projection test or a verified
rational contradiction. The latter check combines equality and
upper-bound rows; coefficients of inequality rows are nonnegative.
The resulting inequality has nonnegative coefficients of all
nonnegative population and neighbor-count variables, but a
strictly negative right-hand side. A floating solver was used only
to propose these rational certificates; the replay verifies each one
with ordinary integer arithmetic and no numerical solver.

The projection check uses an integer direction in basis
coordinates. Bound the projection of every profile in each
color to its minimum and maximum, subtract the four mandatory
basis contributions, then test the first moment. For a
stronger test, for any selected integer (t) the convex
quadratic (z^2-tz) has its maximum on that color's projection
interval at an endpoint. Multiplying each endpoint bound by
the corresponding population gives the second-moment
inequality tested in the replay.
