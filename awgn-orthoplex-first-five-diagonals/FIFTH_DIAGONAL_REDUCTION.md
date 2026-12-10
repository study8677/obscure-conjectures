# Fifth diagonal: rigorous reduction to one singular triple

For n=k+5, k≥3, the number of singular blocks in a limiting orthoplex code
is k, k+1, or k+2. The first two ranks use the established tangent lower
bounds. At k+2 singular blocks there is exactly one site beyond the
minimum two sites per block. The extra site is either a lone regular
site (all singular blocks are pairs) or the third vertex of the
unique singular triple (all other singular blocks are pairs).

The first of those two cases is now formalized. Rotate the lone site
to a coordinate axis, project the remaining sites onto its complement,
and renormalize. For two remaining sites the lost coordinates a,b are
small and satisfy one-sided caps s·a,s·b≤K. Hence the omitted product
s·a·b is bounded below by minus K times their uniform smallness bound.
A direct signed estimate controls the possible amplification by
renormalization. Use the clipped tangent energy on the projected
fourth-diagonal code: its value is at most the original energy plus
a vanishing uniform error. This avoids any monotonicity assumption on
the generic original energy function. The fourth-diagonal lower bound
then applies. All ranks except the one-triple case are discharged in
`AWGNFifthDiagonalReduction.lean`; this is not a full fifth-diagonal result.

Useful pieces for the remaining triple:
- A strictly positive dependence on a nonacute unit triple has every
  coefficient strictly below one half. At equality the other two
  vectors would have to act like a single unit vector; their nonacute
  mutual dot product rules this out.
- A singular block with normalized weights at most one half contributes
  the same minimum tangent mass per cross-block pair as a paired block.
  The selected-edge proof sums both orientations, disjointly, and
  permits a vanishing excess above the quarter cap on weight products.
- A positively dependent block has trivial polar within its own span:
  a vector with all site projections nonpositive must have them all
  zero. Equal site projections likewise vanish. These are the needed
  limiting normality tests.
- The conditional theorem `weighted_planar_convergent_block_lower`
  already proves the target energy for a finite list of k+2 weighted
  blocks if the scaled centroids converge in a common two-dimensional
  normal space. It does not yet supply those limits for physical
  one-triple configurations; the unbounded moving-frame estimates
  for a singular triple also remain to be proved.

The finite independent script verifies 4,335 signed singleton score
comparisons and 2,160 weighted edge inequalities at exact rational inputs.
It does not test arbitrary limiting spherical codes or the conclusion of
the one-triple branch.

## Follow-up: bounded singular triple and one heavy direction

The bounded geometry no longer assumes a common normal plane as external
input. If the square-root-scaled affine centroids stay bounded, pick
convergent subsequences. The limiting centroid is orthogonal to its own
block by its affine-minimum equations. It is orthogonal to all other
blocks by the one-sided site score cap and the positive limiting convex
dependence. The kept rows then span a space of codimension two.
A checked Gram–Schmidt construction gives a fixed orthogonal map into
a common coordinate plane. Existing sign/weight theorems and planar
selection give the matching lower bound, including for a singular triple.
The formal theorem `fifth_diagonal_reduce_to_unbounded_triple` consumes
this result and discharges the bounded triple branch.

The normalized profiles of arbitrary singular block sizes are also
normal to the kept rows, and a heavy profile is nonacute against
every other profile. There cannot be five heavy profiles. The genuine
weighted one-heavy lower theorem is now formalized: its k+1 finite
blocks lie in a half-plane and alone supply the required tangent mass.
An analogous, conditional finite-side selection lemma covers two
independent heavy directions if supplied their polar geometry.
Remaining work includes collecting the full mixed-scale case split
and controlling the projected scores for opposite, three-, and
four-heavy branches with the triple's two internal frame directions.

The new exact rational fixture script verifies 540 fifth-diagonal
codes (bounded, one-heavy, and two independent heavy profiles)
and 127,920 selected ordered site terms. Those canonical examples
do not establish arbitrary asymptotic moving-frame cases.

The actual two-independent-heavy wrapper is now formalized as
`all_singular_two_independent_heavy_weighted_lower`. It derives the acute
polar constraints from the original site caps and positive moving weights.
Independence is expressed as a strictly positive two-vector Gram
determinant. Opposite heavy rays and the three-/four-heavy configurations
are not covered by this wrapper.

## Compact extraction and remaining shapes

The input to `fifth_diagonal_reduce_to_heavy_residual` is still the
original fifth-diagonal tangent-energy lower bound. On any proposed bad
subsequence, compactify the actual scaled centroid of each block by dividing
it by one plus its coordinate L1 norm. The normalized profiles and inverse
norms have a common subsequential limit. Positive inverse norm recovers
an ordinary finite scaled centroid; zero inverse norm gives a nonzero limit
direction. The heavy directions are all normal to the limiting component
span and pairwise nonacute. Five such directions cannot occur in a plane.
The checked dispatch discharges zero heavy rays, one heavy ray, and
two independent heavy rays. A collinear nonacute pair is certified opposite
by a positive linear dependence, in the original coordinates. The only
remaining hypotheses concern the same single singular triangle with
two opposite heavy rays, three heavy rays, or four heavy rays.

For those remaining cases, `moving_orthogonal_rows_from_independent_limit`
gives an exact moving block frame: Gram–Schmidt coefficients converge,
the rows are tail-orthogonal within a block, and limiting squared row
norms are strictly positive. It avoids introducing any square roots.
`convex_block_frame_budget` bounds the cross effects of these affine
difference rows against another centroid or frame by the weighted
deficit of that exact block pair. It does not yet bound the scores after
projecting all centers into the moving common normal plane.

Independent fixture replays:
- `python3 scripts/verify_fifth_heavy_dispatch.py`: enumerates 32
  primitive integer directions (coordinates between -3 and 3), rejects
  all 201,376 five-direction subsets, checks exact opposite coefficients
  and orthogonality where relevant, and tests 28,592 pairs of points in
  the finite common polar of independent pairs. Its finite lattice is
  not a substitute for the general real-plane theorem.
- `python3 scripts/verify_fifth_weighted_frame.py`: independently
  computes exact rational site vectors and unnormalized Gram–Schmidt
  rows, verifies their coordinate representations and orthogonality,
  and checks 2,700 cross-score inequalities on 720 unit-block samples.
  It does not replay the arbitrary-sequence limit or the final mixed-scale bound.

The fifth diagonal is not fully resolved. These are reproducible cloud
checkpoints, not an independent Codex review or a repository submission.

The frame lemmas also have actual-code wrappers. The block frame is
orthogonal to its own moving affine center, and a single positive product
floor for all barycentric weights gives the cross bound uniformly on a
tail for every distinct pair of blocks. These wrappers are
`singular_block_moving_frame` and `singular_pair_affine_frame_budget`.

`singular_block_moving_unit_frame` normalizes each difference row
exactly while preserving convergence of its coefficients and own-center
orthogonality. This prepares the diagonal-identity Gram matrix once
rows of all components are assembled; a bound after the common moving
projection is still needed for the three remaining branches.

`all_centroid_unit_frames_common_tail` chooses the exact unit frame
for every block and supplies one shared coefficient-norm cap and one
common validity tail, including when block dimensions differ.

## Owner-indexed common projection

The full moving frame is indexed by actual block and a local affine row.
Its count matches the rank; there is one row for each pair and two for
the triangle. Unit diagonal and zero off-diagonal entries for rows
inside a block hold exactly. The cross entries of the Gram defect and
centroid-frame products carry the deficit of their owners. If a scaled
centroid grows, the corresponding row profile may also grow, but its
profile divided by the scale still converges to zero. This yields an
eventually independent global frame and a valid small-profile solve.

The mixed correction estimate `physical_owned_projection_bound` now
works with disjoint groups of these actual centroid blocks. Reordering
frame rows preserves the residual and keeps the triangle's two rows tied
to one centroid. The bound separates the source/target deficit term and
the remaining-row leakage, with multiplicity accounted for explicitly.
The factored limit envelope retains separate constants for cross-frame
and centroid-frame scores. The three residual energy branches still
need their geometric cancellation and energy selection applied to this
bound; this checkpoint does not prove them.

`python3 scripts/verify_fifth_owned_gram.py` independently uses exact
rational pair/triangle unit blocks and separately perturbs their bases by
rational rotations. It tests positivity and affine frame identities,
the pointwise and coarse score budgets, the exact projected dot
identity, and the owner-aware correction bound. It exercises 48 static
configurations, 1,776 nonzero off-diagonal Gram entries, and 48 nonzero
projection corrections; the triangle occurs as both source and target.
This is not an asymptotic test.

The general `normalized_profile_limit_through_moving_frame` lemma
also checks that moving projection preserves a bounded normalized
profile when its dot products with the frame rows have vanishing
envelopes. It is stated without choosing coordinates on the common
normal plane.

## Opposite-pair scalar closure with the owner frame

The bounded and divergent scalar alternatives now feed the actual
weighted site-edge theorem, including when the triangle is the chosen
anchor or a finite receiver. Row-owner multiplicity is absorbed in a
uniform finite-receiver envelope. Compact profiles and the limiting
frame provide a common coordinate rotation, after which the normal
line cancellation gives the scalar coefficient used in the energy
selection. The theorem `weighted_opposite_rays_with_owner_frame`
closes the branch from the explicit owner-frame bounds; connecting
this frame directly to the outer rank dispatch is a separate step.

`python3 scripts/verify_fifth_opposite_weighted.py` tests 72 exact
static rational configurations and 8,712 selected ordered site terms,
including bounded and diverging transverse-profile fixtures and a
triangle in each placement. It does not prove a sequence limit.

The opposite-pair branch is now integrated: the
`all_singular_opposite_heavy_centroids_lower` theorem builds the
needed frame and cancellation from the actual original sites. The
rank dispatch enumerates all finite blocks and uses this theorem to
close the opposite-pair case. The precise remaining premise of
`fifth_diagonal_reduce_to_three_four_heavy` consists only of three
or four heavy centers in the mixed-scale limit. This is a reduction,
not yet a proof of the entire fifth diagonal or the original conjecture.

A triple whose directions positively span the normal plane is also
fully integrated. Finite centers then vanish in the limit, and a
balanced moving convex combination of the three heavy centers has
zero projected center. The owner-aware finite-receiver bound transfers
this to the actual scores; the weighted energy theorem selects one
site-block edge per unordered pair of macro groups. The only remaining
premise of `fifth_diagonal_reduce_to_degenerate_three_four` is a triple
containing an opposite pair, or four heavy directions.

`python3 scripts/verify_fifth_spanning_three.py` tests 42 static
rational positive-spanning codes, verifies the positive balancing
coefficients cancel exactly, and checks 6,552 selected ordered site
terms. Both triangle placements are exercised; this is not an
asymptotic test. For the four-heavy branch, the new owner-aware
two-group estimate applies also to a nonnegative subweight dominated
by the target weights. In particular, the full group and one weighted
receiver can share the same error envelope. Relating this envelope to
the four-heavy geometry remains part of the outstanding proof.
