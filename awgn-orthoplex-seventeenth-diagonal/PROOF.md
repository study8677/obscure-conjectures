# Gap 17 of the AWGN orthoplex coefficient conjecture

Let k >= 3, n = k+17, M = n+k. For a unit-vector code X with M
ordered sites, let E_s(X) be the sum of exp(s times the Gram entry) over
ordered distinct sites. We prove that inf_X E_s(X) tends to 4 k(k-1). Distinctness
need not be required for the lower bound; the upper construction consists
of distinct sites for all sufficiently large s. The published relation
between this optimized energy and the normalized ML error is Eq. (34) of
the paper, with the scale s=n gamma/4 and an error that tends to zero.
We use that published estimate, not a new Gaussian-tail estimate.

## Optimizer compactification and block accounting

For a contradiction to the lower limit, pick a fixed positive deficit and
a sequence of scales tending to infinity, with one tuple of unit vectors
at each scale whose energy has the deficit. Nonnegative terms give a
uniform upper bound on every scaled Gram entry, because exp(z) >= 1+z.
Finite-dimensional compactness gives a pointwise convergent subsequence.
Every limiting off-diagonal Gram entry is nonpositive; otherwise its
scaled score would become arbitrarily large.

Connect two indices when their limiting inner product is strictly negative.
The different connected components have pairwise zero cross Gram entries.
Inside each component G is positive semidefinite and has nonpositive
off-diagonal entries. If G annihilates a nonzero x, the quadratic form
does not increase on replacing x by |x|. Thus |x| is also a kernel vector.
If one entry of |x| is zero, its row equation and the nonpositive
off-diagonal entries force the entries of all its neighbors to vanish,
hence connectedness forces every entry to vanish. Therefore the kernel
contains a strictly positive vector. If its dimension were at least two,
a nontrivial combination could be chosen to have a zero entry, again a
contradiction. Each singular block therefore has one positive dependence.
Normalize its weights to sum to one. By the triangle inequality any weight
is at most the sum of the others, so is at most 1/2.

Write s0=k+d for the count of singular blocks, e for the sum of their
cardinalities minus two per block and b for the number of sites in
nonsingular blocks. Then 2d+e+b=17. The rank is M-s0=n-d, so 0<=d<=8.
For d>=2 and b>0, deleting the finite-scale regular frame is the route to
gap 17-b in [4,16]. The relevant input is the earlier generic indexed
projection theorem with bounded scaled Gram entries and the orthogonal
limit decomposition, not an unquantified deletion at the limit. Rank eight
with b=0 has e=1: a single original triple and all other blocks pairs.
An arbitrary projection along a triangle vertex does not give a valid
sitewise o(1) correction; the rational scratch fixture shows an order-one
increase. Use actual weighted block centroids instead.

## Why a regular frame can be deleted at finite scale

Let $\tau$ index the $b$ regular sites, and let $G_t$ be their
finite-scale Gram matrix. Its limit is positive definite: regular
blocks have full rank, different limiting blocks are orthogonal,
and $b$ is fixed. Thus, for large $t$, $G_t$ is positive definite
with inverse bounded uniformly. Put $s=s_t$. Replace the positive
off-diagonal entries of $G_t$ by zero to form $H_t$, leaving the diagonal
unchanged. The scaled score cap implies $G_t-H_t=O(s^{-1})$ entrywise.
Consequently $H_t$ is also uniformly positive definite. Its inverse
is entrywise nonnegative: choose $\gamma\ge\lambda_{\max}(H_t)$;
$I-H_t/\gamma$ is entrywise nonnegative and has spectral radius less
than one, hence the geometric series for $H_t^{-1}$ has nonnegative
entries. The resolvent identity then gives
$G_t^{-1}-H_t^{-1}=O(s^{-1})$.

For an outside site $i$, let $c_i$ be its vector of correlations with
the regular sites. It tends to zero, and its positive part has size
$O(s^{-1})$ by the same cap. The correction subtracted from the
$i,j$ correlation by orthogonal projection away from the regular
frame is $c_i^\top G_t^{-1}c_j$. In the term with $H_t^{-1}$,
the same-sign parts are nonnegative and the mixed-sign parts are
$o(s^{-1})$ in absolute value. The resolvent-error contribution
is also $o(s^{-1})$, since both correlation vectors tend to zero.
Thus the scaled postprojection score is at most the original scaled
score plus $o(1)$. The projected norms are at most one and tend to
one. Renormalization cannot increase a negative score and increases
a nonnegative bounded score by $o(1)$. The retained sites are now
unit vectors in dimension $n-b$, with $M-b=(n-b)+k$ sites and bounded
scores. For a tangent potential, use $\psi(x)=\max(0,1+x)$ on the
projected configuration. If two scores satisfy $y\le x+\eta$,
then $\psi(y)\le\phi(x)+\eta$ since $\psi$ is increasing and
1-Lipschitz and $\psi\le\phi$. There are finitely many retained
ordered pairs, and discarded terms are nonnegative; thus the
lower bound for the reduced gap transfers with an error tending
to zero.

## Weight compensation and rank dispatch

Let alpha, beta be the normalized positive kernel weights in two distinct
original blocks, with each weight at most one half. For every nonnegative
potential phi with phi(z)>=1+z, termwise domination gives
sum_ij phi(z_ij) >= 4 sum_ij alpha_i beta_j phi(z_ij)
                  >= 4(1 + sum_ij alpha_i beta_j z_ij).
The inner sum is the scaled dot product of the two weighted centroids.
The argument uses a bound on each weight, not equality with one half,
so it also applies to the original triple. A family of disjoint weighted
effective labels can then transfer designated near-nonnegative scores
back to disjoint groups of original-site terms.

For the b=0,d=8 branch, r=k+2, kept rank r+7, n=r+15 and original
singular count r+6. The compact kernel reduces the bound to the dependent/nonspanning
heavy-vector family. The rank-eight closure below treats this family while
retaining the genuine original weighted blocks, including the triple.
The other codimensions follow the indexed reduction in
[the Lean dispatch](lean/AWGNSeventeenthCodimReduction.lean): when
there are no regular sites, residual ranks zero and one are the direct
physical-rank estimates, ranks two through four are the corresponding
all-singular lower estimates, and the remaining ranks five through
eight are closed as detailed below. When there are regular sites and
the residual rank is at least two, the projection above gives a gap
in 4 through 16 and the already proved ordered-energy lower bounds
for those gaps apply.

## Upper construction

For g=17 and h=s^(-2/3), put P=gh^2 and F=(g-1)h^2. Use two vectors
u_i^± for each of the first k axes, and a single vector w_j for each of
the g extra axes. The own-axis coefficients of u_i^± are ±(1-P)/(1+P)
and their coefficients on all extra axes are -2h/(1+P).
For w_j use (1-F)/(1+F) on its own axis and -2h/(1+F) on every other
extra axis. These are unit vectors by (1-P)^2+4P=(1+P)^2 and its F analogue.

For pairs of sites from distinct signed axes, the dot product is
4P/(1+P)^2. Opposite signs from the same axis have
(-1+6P-P^2)/(1+P)^2. A signed-axis site and an extra-axis site have
(-2h(1-F)+4(g-1)h^2)/((1+P)(1+F)). Two distinct extra-axis sites have
(-4h(1-F)+4(g-2)h^2)/(1+F)^2. Each formula follows by summing the shared
nonzero coordinates. The first scaled score tends to zero since sh^2 ->0;
the other three tend to negative infinity since sh -> infinity. There are
4k(k-1) ordered pairs of the first kind, so the upper limit is the target.
The separate Python verifier checks exactly the four formulas and pair
counts on multiple rational scales, not the proof of the lower limit.

## Residual layout bookkeeping (proof assembly notes)

In the weighted reduction, call a compact limit label heavy if its
normalizing weight tends to zero. The limit is formed by choosing the
weight so that weight plus scaled centroid size is one; a heavy limit
vector is therefore nonzero. After multiplying a pairwise upper score
bound by the two weights, any pairing involving a heavy label has a
nonpositive limiting dot product. A positive dependence with support
spanning its subspace makes every exterior heavy dot product zero:
take its inner product against the dependence, and use positivity of
the coefficients and nonpositivity of each summand. An independent
family is removed through its span, rather than treated as dependent.

Write q for the count of cover groups, a for the sum of their tail ranks,
b' for the number of raw labels (not the earlier regular-site count b),
f for the number of finite labels, and h=a+b'+q for height. At residual
rank d the target count is f+h-d=k. At d=6, once h is between 7 and 9,
the bounds a+b'+c=6, 2q+b'<=h and q>=2 imply q<5, b'<7 and h<=q+6.
The independent fixture enumerates the resulting 21 integer triples.
At d=7 the residual exclusions force saturation, a+b'=7: substituting h=q+7 into f+h-7=k gives q+f=k. The saturated
witness then feeds q+f labels into the same energy transfer. At d=5,
the terminal call after the two-macro reduction constructs either a
two-macro witness or a one-macro witness with the first slot chosen
by weights (1,0,...,0); the earlier cardinality invariant gives exactly
the target k, and the helper proves disjointness of the resulting groups.

For d=8 in the dependent nonsaturated branch, 2<=q<=a and a+b'<=7.
For h=7,8,9, possible b' at each q are exactly 0 through h-2q when
h-q<=7. This is the 27-row low-height table checked by a fixture.
At h=10 the budget leaves q=3,4,5; one first eliminates the nine
combinations with a+b'=10-q and a>=q. Above h=10 the high cuts forbid
a=5,6,7, hence h=a+b'+q<=7+4=11. Equality then gives
(h,a,b',q)=(11,4,3,4). The geometric closures, not the integer
calculation, are the substantive parts of the rank-eight reduction.
They are supplied in the source closure of the theorem, rather than
being assumed as standalone hypotheses of the public theorem.

At this final profile every group has one tail, and the final target from
the residual family is three labels because h-8=3. A rank-two circuit in
the normal plane merges three of five labels into one, leaving three.
A rank-one circuit merges an opposed pair into one and makes the
remaining normal dimension one, leaving four labels before the line
step. For the line step the next pair must contain a history when only
one compact nonhistorical label remains. Retuning the histories uses actual
physical probes and preserves old orthogonality; the exact theorem covers
two histories, history plus cover, and history plus raw. The registered
labels after the last merge give three usable labels, not just a count:
the conclusion controls their pair scores and passes a jointly sampled
family to the original weighted energy theorem.

## Optimal packing correlation and the paper's error limit

The undeformed configuration consisting of $k$ signed axes and 17
additional singleton axes has maximum off-diagonal correlation zero.
A strictly negative maximum is impossible. In fact, in a nonzero
linear dependence among such vectors the coefficients cannot have mixed
signs: moving the negative terms to the opposite side would equate two
positive combinations with disjoint supports whose mutual inner product
is strictly negative, whereas that inner product would be a squared norm.
After changing the common sign, a dependence cannot omit a vector either:
dotting the relation with an omitted vector would make its left side
strictly negative. Two linearly independent dependences could therefore
be combined to produce a nonzero dependence with a zero coefficient,
which is impossible. The nullity would be at most one, in contradiction
to $M-n=k\ge3$. Thus the optimal correlation is exactly zero.

The soft energy in the paper uses this correlation as a shift, and
its ordered-pair normalization and scale $s=n\gamma/4$ then agree with
the energy above. Once both upper and lower bounds are established for
the energy for fixed $k,n$, their limit is unchanged along this scale.
Corollary 2, Eq. (34), bounds the discrepancy from the normalized
optimum ML error by $O((n\gamma)^{-1})$. The difference tends to zero
as $\gamma$ tends to infinity. Theorem 2, Eq. (35), identifies that limit
with the leading coefficient, finishing the transfer without assuming
anything about the shape or uniqueness of an optimizing code.

## Final score-to-energy estimate once the geometric witness is supplied

Every effective label is a convex combination of original block
centroids, with disjoint supports in the original blocks for distinct
effective labels. Expanding each centroid expresses the effective
label as a convex combination of original sites with maximal weight
at most one half: the site belongs to exactly one block, whose internal
weight is at most one half, and the additional block coefficient is at
most one. Hence for each ordered designated edge of effective labels
the factor-four tangent bound above applies even after the retunings.

Let there be k(k-1) distinct ordered designated edges, each having
scaled score lower limit at least zero along the common subsequence.
Fix eta>0. For each edge its score is eventually at least -eta.
The maximum of the finitely many tail thresholds works for every edge.
On that common tail, each edge contributes at least 4(1-eta) in original
site terms. No ordered original site pair is used twice because the
site supports of distinct effective labels are disjoint and the
designated edges are distinct. All unused terms are nonnegative.
It follows that the energy is eventually at least
4k(k-1)(1-eta) on this common subsequence. A positive fixed deficit
is impossible by taking eta strictly smaller than the deficit divided
by 4k(k-1). To upgrade this to an eventual lower bound on the initial
sequence, start the construction with any putative subsequence that
violates the lower bound. Its extracted subsequence would have the same
fixed deficit and give the same contradiction.

## Exact formal closure and reproducing the constituent estimates

This proof uses the constituent Lean estimates in the included complete
source closure, not assertions about whether a finite fixture happens to
succeed. The [rank-five](lean/AWGNSeventeenthFiveCodimFiveClosed.lean),
[rank-six](lean/AWGNSeventeenthSixLowerGivenRankSeven.lean),
[rank-seven](lean/AWGNSeventeenthSevenDiagonalActualClosed.lean), and
[rank-eight](lean/AWGNSeventeenthCompleteEnergy.lean) terminal modules make
the case division explicit. Each returns the corresponding eventual energy
bound. At the rank-eight terminal, the input census is reconciled with
the compact residual argument in
[the compact reduction](lean/AWGNSeventeenthRankEightCompactRemainder.lean).
The finite certificates only replay the listed arithmetic inventories
and the rational upper configuration; the geometric implications are
checked by the Lean kernel. The complete closure is materialized using
the command in the [README](README.md).

The [paper-facing module](lean/AWGNGeneralSeventeenthComplete.lean) composes
the closed rank dispatch with the uniform-in-code lower bound and the
uniform upper construction. Its first theorem is the energy statement.
Its second theorem states the exact error-limit transfer with the
published quantitative estimate as an explicit hypothesis. The source
and normalization of this estimate are identified in [SOURCE.md](SOURCE.md).
