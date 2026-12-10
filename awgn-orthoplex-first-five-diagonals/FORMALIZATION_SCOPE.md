# Formalization scope and remaining obligations

This is a pure Lean 4.36.0 scaffold for the analytic proof in PROOF.md,
without Mathlib. The validation runner compiles each module with
warnings-as-errors. Every module recursively audits each local
declaration with the whitelist propext, Classical.choice and Quot.sound.

Formalized:
- Constructed ordered real field as the quotient of rational Cauchy
  sequences; rational embedding, sequential completeness, finite cube
  compactness, sphere-code subsequences and basic limit algebra.
- Limits of code Gram entries, preservation of unit diagonal, and
  nonpositive off-diagonal Gram entries under the bounded t-scaled
  correlation hypothesis.
- Finite-dimensional linear algebra, connected negative components
  of the support graph, PSD radical and positive one-dimensional
  connected kernel. Orthogonal component decomposition yields the
  exact alternatives k or k+1 singular blocks in the three diagonals.
  Traced block origins concatenate to a permutation of all original
  indices, with no duplicate index across or within blocks. The rank
  split preserves the site indices of discarded independent blocks,
  singular tails and singular anchors.
  Every positive unit-code dependence can be normalized with
  individually at most one-half weights on a connected singular
  block.
- Stable invertibility, continuity of solutions and inverse coefficients, exact reconstruction
  within moving independent spans and coefficient convergence,
  an entrywise inverse perturbation bound, nonnegativity of the clipped
  inverse via a positive comparison vector, and the complete one-sided
  vanishing scaled error when projecting off the independent limiting
  block span (the linear algebra estimate in §3 of PROOF.md).
- Affine-difference independence under a unique normalized relation;
  moving centroid construction, its limiting positive weights and zero
  centroid, eventual orthogonality, and the squared-norm minimum lemma.
- Augmented affine dependencies lift continuously after orthogonal
  projection when the selected augmented columns fill the complement.
  A complete singular block plus independent orthogonal tails gives
  the required augmented independence. The centered simplex has
  formalized zero sum and the negative cross inner products. The actual
  indexed first branch now constructs convergent affine relations from
  the normalized kernel weights of the original singular blocks.
  Per-site tags identify the actual limiting cross weight as the
  product of the two site weights divided by the number of blocks.
- Rank-one moving orthogonal complements have a nonvanishing normal
  converging to a nonzero limiting normal. Every vector in the actual
  complement is a scalar multiple of that normal. This is instantiated
  for the original indexed discarded span and projected differences.
- Ordered-real signed pair mass, bounded retained cross products
  without square roots, weighted centroid deficit bounds, and the
  scaled transverse-dot error bound from coordinatewise controls.
  Gram-inverse coefficients bound all projection coordinates from the
  cross-inner-product cap, with a scalar error absorption lemma.
- Outer-product tensor identities, block cross-sum expansion into
  Cartesian products, and finite weighted-tangent energy assembly with
  raw weights, conditional on the finite energy certificates.

- The r=k lower bound for the ordered energy is verified at the
  original indexed points, for nonnegative tangent majorants satisfying
  1+u≤φ(u), conditional on convergence and the prescribed uniform
  scaled correlation upper bound. The exact raw tag mass, tensor
  cancellation, overlap-free energy injection, and weight cap are
  included, not assumed. The r=k+1 centroids are now instantiated:
  their actual site weights converge and are ultimately positive,
  their centers tend to zero and are orthogonal to the required spans.
  Their actual decomposition into a common normal component plus
  an orthogonal projection onto the differences is verified. For
  two nonempty sign groups, the real signed selector removes one
  chosen maximal index at each sign, counts the retained pairs, and
  proves their sum is nonnegative (including ties).

- The second branch has an original-indexed transverse error bound:
  the difference projection has coordinate size at most a constant
  divided by the scale plus a vanishing factor times the normal
  amplitude. The amplitude tends to zero. The normalized dot-error
  and a finite signed selector provide the selected-pair score bound
  for both sign groups present and for the single-sign cases, under
  the stated uniform error hypotheses.

- The second branch r=k+1 now proves the ordered original-site
  energy lower bound for a convergent unit limiting configuration,
  positive divergent scale, uniformly bounded scaled correlations,
  and a nonnegative tangent majorant. Selected unordered block pairs
  lift to distinct ordered original pairs, preserve total mass, and
  transfer the projected weighted score to the original score.
- Both branches feed a compactness contradiction: the same lower
  bound holds eventually for every sequence of unit codes with a
  positive divergent scale and any nonnegative tangent majorant.
  This is a complete abstract lower bound, not a full AWGN theorem.

- The exponential is constructed on the completed reals using positive
  Taylor partial sums and reciprocal at negative arguments. Lean proves
  nonnegativity, the tangent and geometric inequalities, and quantitative
  small-positive and large-negative bounds.
- For all sufficiently large real scales, an exact unit code from rational
  stereographic normalization attains the matching upper budget. The
  cube bracket is constructed with the Archimedean theorem. Four dot
  formulas and the exact count of ordered leading pairs are verified.
- The main variational theorem square_free_variational_energy_optimum
  joins the uniform lower and upper bounds in the original dimensions
  for k≥3 and n−k in {1,2,3}, with no Mathlib dependency.

Still open outside the verified variational core:
- The paper's channel-error transfer theorem is used in the mathematical
  argument but not re-proved in Lean. The kernel-checked theorem is the
  ordered Gaussian soft-energy optimum, not a formal model of the
  receiver or an error probability.

- Obtain the required independent Codex CLI verdict; the mathematical
  cross-check of the analytic argument is not a substitute.

A few generic field modules deliberately share one class context and
disable only the unused-section-variable style linter. The kernel,
warning-as-error validation and recursive axiom audits remain active.
