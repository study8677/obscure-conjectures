# A deletion lemma for the bounded fourth diagonal

The at-least-size selector and its bounded-branch application are now
formalized. The exact-size form below is proved mathematically.
It proves the previously missing finite planar selector for arbitrary
cardinality. Combined with the general-cardinality unbounded proof in
PROOF_N7_K3_MULTISCALE.md and its connected-rank prerequisites in PROOF.md,
it gives the fourth diagonal (n=k+4), (k\ge3), at the mathematical
level. The complete Lean fourth-diagonal package here is still only
((n,k,M)=(7,3,10)). No additional case is claimed to have passed
independent review.

## Lemma
For any finite list of (r\ge3) planar vectors (z_i) (zeros and
repetitions allowed), one can choose exactly
(\binom{r-2}{2}) distinct unordered index pairs whose dot products sum
to a nonnegative value.

### Case 1: their convex hull does not contain zero
The convex hull is compact (it is the continuous image of a compact
simplex). A point (u) of minimum norm on it has nonzero norm. For each
(z_i), the segment (u+t(z_i-u)), (0\le t\le1), lies in the hull;
expanding the squared norm and taking the right derivative at zero
gives (u\cdot z_i\ge\|u\|^2>0). In coordinates along (u) and its
perpendicular, all first coordinates are nonnegative.

Apply the scalar sign selector to the second coordinates: retain every
within-sign pair; between signs retain the pairs not incident to a
chosen largest magnitude in either sign group. If there are two groups,
of sizes (p,q\ge1), the retained count is
(\binom p2+\binom q2+(p-1)(q-1)=\binom{r-1}{2}).
Their transverse sum is nonnegative: if (A,B) are the nonmaximum
magnitude sums, each within-group contribution is at least
(A^2/2) or (B^2/2), and the cross contribution is (-AB).
For a single group take all pairs, whose transverse products are
nonnegative. Longitudinal products of every retained pair are
nonnegative. If there are more than (\binom{r-2}{2}) retained edges,
take the required number with largest *full* dot products. This keeps
nonnegative total: the mean of the largest (q>0) numbers is at least
the overall mean; for (q=0) take the empty set.

### Case 2: their convex hull contains zero
There is a convex dependence on at most three indices, with each
coefficient in its support positive. For an elementary proof, choose a
representation of zero with the smallest support. If it had at least
four indices then the associated augmented vectors ((1,z_i)) in
(\mathbb R^3) would have a nonzero linear dependence (b_i); its
coefficients sum to zero so it has both signs. Subtract
(\min_{b_i>0}\alpha_i/b_i) times that dependence from the positive
convex coefficients. All remain nonnegative, their sum and centroid
are unchanged, and one vanishes, contradicting minimality.

Pad the support to a set (A) of exactly three distinct indices if
needed, assigning zero coefficients to the padding. Let
(S=\sum_{j\notin A}z_j). Since
(\sum_{i\in A}\alpha_i(z_i\cdot S)=0), at least one support index
(i_0) has (z_{i_0}\cdot S\ge0). Retain the (r-3) edges from
(i_0) to every index outside (A). Delete (i_0), and apply the
lemma inductively to the list of (r-1) remaining vectors.
Those retained edges do not touch (i_0); adding the new edges gives
(\binom{r-3}{2}+r-3=\binom{r-2}{2}), with nonnegative combined
score. The base (r=3) is empty, so this induction never calls the
lemma for fewer than three points.

## Use in the fourth-diagonal geometry
For (n=k+4), the only new rank regime has (k+2) singular blocks,
each an antipodal pair; the normal complement has dimension two.
In the fully bounded scaled-centroid branch, pass to a subsequence on
which all (k+2) normalized centroids converge in that plane. Apply the
lemma to those limits, and keep the same (\binom{k}{2}) block pairs
along the subsequence. Their scaled centroid score sum is at least
(-o(1)). Each gives eight distinct ordered site terms, hence the
tangent lower bound is (8\binom{k}{2}-o(1)=4k(k-1)-o(1)).

For unbounded branches, the two-group projection budgets and exact
cancellation estimates use a fixed finite number of sites; their
arguments and edge counts for general (k) are spelled out in the
general-cardinality paragraph of PROOF_N7_K3_MULTISCALE.md. In the
degenerate-three case the sign-independent variant in PROOF_N7_K3.md
also applies to any fixed number of finite receivers: use the limit for
each individual mixed receiver and the same limiting nonnegative
finite-pair products. Together with the matching upper construction
and the paper's published receiver transfer, this is the mathematical
fourth diagonal. A pure-Lean port of the remaining cases and independent review are
still outstanding.

The exact replay script checks the construction on finite collections
of integer planar vectors; it does not establish the general lemma.

## Lean bridge and exact replay

`AWGNPlanarGeneralSelector.lean` proves the at-least-size form for
arbitrary finite indexed lists. It formalizes a second proof of the
half-plane/positive-dependence dichotomy that avoids convex compactness.
With an anchor on the positive horizontal axis, a point with positive
vertical coordinate imposes a lower bound on the slope of a separating
normal, and a point with negative vertical coordinate imposes an upper
bound. If those bounds cross, the anchor and the two points have a
nontrivial nonnegative linear dependence. An axis point on the negative
side gives a dependence on two points, and a zero anchor gives one on
a single point. If the bounds do not cross, take an attained extremal
slope; no closed-form nearest-point computation is needed. Retaining
more than the minimum number of pairs avoids trimming. In the dependent
case, deleting up to three different indices (instead of padding to
exactly three) only increases the number of available star edges.

`AWGNGeneralBoundedFourthDiagonal.lean` applies this theorem to
arbitrarily many antipodal pairs with canonical limiting axes and
uniformly bounded square-root-scale midpoint coordinates. It proves the
lower bound (4k(k-1)) for that branch, including passage to a subsequence
of bounded midpoints. The theorem does not establish the general
unbounded branches, arbitrary decompositions, or the receiver transfer.

Replays: `scripts/verify_general_planar_selector.py` checks the exact-size
convex-hull proof on finite input lists. The separate
`scripts/verify_planar_axis_certificate.py` checks exact-rational
axis certificates, distinct pairs, minimum cardinality, and nonnegative
score in the Lean proof's at-least-size variant. Neither is a check of a
continuous asymptotic claim. The full AWGN conjecture remains unverified
and no independent review verdict has been obtained.

The additional `scripts/verify_general_bounded_fourth.py` checks rational
unit site configurations for k=3 through 13 at three finite scales.
It independently evaluates the clipped-linear ordered energy, counts
eight selected ordered terms per pair, and verifies an explicit
finite-scale error bound in those fixtures. It does not test arbitrary
unit code ensembles or the published receiver formula.

Subsequent Lean work ports the one-heavy-ray branch and the two-heavy
linearly-independent-ray branch to arbitrary k. The former uses the
closed-half-plane selector for k+1 finite blocks; the latter keeps all
pairs among k points in an acute common polar cone. The bounded
scalar-transfer implication in the opposite-rays branch is also
generalized, but the full physical opposite-rays branch is not yet
generalized. These are additional conditional sequence theorems, not
unconditional resolution of the fourth diagonal.

Later physical work also formalizes the opposite two-heavy lower bound
for arbitrary k when the limiting axes are canonical, the two heavy
rays are opposite, and the axis and normal-head solves are available.
The two scalar endpoints (bounded and divergent) and their common-tail
transfer both pass Lean. A dispatcher that derives the solves and
reindexes arbitrary heavy sites, and the general three-/four-heavy
branches, are still separate tasks. The exact one-/two-ray replay
covers one heavy and two independent heavy directions, not opposite rays.
