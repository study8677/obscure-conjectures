# Fifth diagonal of the AWGN orthoplex problem: \(n=k+5\)

For every integer \(k\ge 3\) and \(M=2k+5\), the infimum of the
ordered spherical exponential energy converges to \(4k(k-1)\):

\[
\lim_{s\to+\infty}\inf_{\substack{x_1,\ldots,x_M\in\mathbb R^{k+5}\\
\lVert x_i\rVert=1}}
\sum_{i\ne j}\exp(s\langle x_i,x_j\rangle)=4k(k-1).
\]

The proof does not assume an optimizer for the geometric squeeze. If
interpreted as the paper's soft minimum, it uses its own explicit minimum
interface. The optimal packing correlation is zero. The energy scale in
the paper is (s=(k+5)gamma/4). The paper's published quantitative
receiver comparison transfers the same limit to its normalized exact
ML error; this comparison is an explicit theorem premise, not a custom
Lean axiom. The result is for this entire diagonal but **not** for all
of Conjecture 1.

## Lower bound

Take any sequence of diverging positive square-root scales (T).
If the total exponential energy stays below the claimed limit by a
fixed margin, all ordered scaled pair scores are bounded above by a
common constant (K): each exponential term is nonnegative and
majorizes its tangent (1+u). Compactness gives a subsequence of unit
codes with nonacute limiting cross products. Split the limit into its
connected nonacute components. Distinct components are orthogonal;
each is either full rank or has a unique positive dependence whose
coefficients sum to 1. Call the latter components singular.

Counting retained independent sites and using orthogonality gives
(k), (k+1) or (k+2) singular components. The rank-(k) and
rank-((k+1)) ordered energy bounds apply directly in the first two
cases. In the maximal case (M=2(k+2)+1), there is just one extra site
beyond the two required in each singular component. Either this site
is a regular singleton, or one singular component has three sites.
In the singleton case, delete it by projection and renormalization,
then use the fourth diagonal's tangent lower bound. A signed estimate
bounds the loss by a vanishing error, without assuming that every
small cross product involving the removed site has the same sign.

In the remaining all-singular case, take the scaled affine centroid
(Z_t(B)) of each component. The affine weights converge to the positive
limiting dependence weights. Normalizing each centroid by
\(1+\lVert Z_t(B)\rVert_1\) gives compact profiles. If the inverse norm has
a positive limit, the scaled centroid itself converges (finite block);
otherwise a nonzero limiting normal direction remains (heavy block).
All normal profiles lie in the same two-dimensional complement to the
limiting retained frame. Each heavy direction has nonpositive product
with every other profile. There can be at most four heavy directions.

* Zero heavy directions: use the bounded planar selector.
* One heavy or two independent heavy directions: the finite profiles
  lie in a half-plane or an acute polar wedge and supply the required
  comparisons. The actual block weights are used, including the triple.
* Two opposite heavy directions: their convexly balanced centroid
  has one remaining normal component. The owner-sensitive Gram solve
  controls that component's score against the finite receivers, and
  their own comparisons complete the ordered lower bound.
* Three heavy directions with a strict positive spanning dependence:
  positive weights cancel the projected centroid exactly, and its
  scores against finite centroids tend to zero in the original coordinates.
* Three heavy directions with an opposite pair: balance that pair in
  the moving normal plane so its residual is (\rho_t) times the residual
  of the third heavy centroid. Mix the balanced pair and the third
  centroid with weights (1/(1+max(0,-\rho_t))) and
  (max(0,-\rho_t)/(1+max(0,-\rho_t))). The clipped residual is now
  nonnegative on the heavy ray. The corrected cross bound makes its
  projected magnitude vanish. The raw cross deficit may still diverge;
  the signed Gram row estimate controls the product of that deficit
  and the clipping weights rather than assuming the deficit has a
  finite limit. All finite blocks lie on the ray opposite the third
  heavy direction, so their limiting pair scores are nonnegative.
* Four heavy directions: they form two opposite pairs on orthogonal
  lines. Balance each pair; the two resulting projected centroids
  have zero dot product. Localized owner-aware projection estimates
  recover zero limiting raw scores between the balanced pairs and
  between each pair and each finite centroid. The finite limits are
  all zero. Details are in [the four-ray proof](PROOF_FIFTH_FOUR_RAY.md).

For the heavy cases, comparisons of balanced groups are convex
combinations of actual block-pair comparisons. Select an attaining
actual pair for each required macro pair. Different macro pairs select
different unordered block pairs, and the affine weights on each
physical block tend to coefficients at most (1/2). The tangent
inequality and nonnegativity then give at least 8 energy units per
unordered macro comparison in the limit, counting both orientations.
The planar selectors and balances yield the same count as
(\binom{k}{2}) macro comparisons, so the lower bound is (4k(k-1)).
This contradicts a fixed energy deficit. Compactness in this argument
uses arbitrary divergent sequences, thus it yields uniform eventual
bounds; both real square roots and the exponential tangent inequality
are proved in the package.

## Upper bound and paper transfer

Use the rational stereographic construction with (k) opposite pairs and
five remaining sites. The (4k(k-1)) ordered selected comparisons have
scaled limiting score zero; every other ordered comparison tends to
minus infinity. This gives the matching upper bound uniformly at all
sufficiently large positive real scales. The proof also derives the
orthoplex correlation zero and applies the explicit receiver comparison
from Corollary 2, Eq. (34), in the source version. Theorem 2 and Eq. (35)
give the paper's limiting coefficient interpretation.

Lean entry points (4.36.0, no Mathlib):
- `fifth_diagonal_square_lower`: all rank/heavy cases, for any
  nonnegative tangent-majorizing test function.
- `fifth_diagonal_variational_squeeze`: matching exponential lower
  and upper, with no optimization or receiver hypothesis.
- `fifth_diagonal_soft_optimum_limit`: paper soft minimum interface.
- `fifth_diagonal_error_limit_of_published_bound`: normalized ML
  receiver limit from the published bound.

The external scientific review gate is still outstanding. This
checkpoint is not a repository submission or Release.
