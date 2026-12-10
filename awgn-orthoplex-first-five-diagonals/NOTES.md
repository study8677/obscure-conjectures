# Auxiliary planar variational target (not the original physical problem)
Let r=k+h. For z_i in R^h write E = sum over i != j of exp(z_i dot z_j).
The conjectural infimum is k(k-1); an upper bound with that value follows for every h>=1:
take h distinguished vectors with T^2 in their own coordinate and -1/T in the others,
and take the remaining k vectors all equal to (-1/T,...,-1/T). Pair scores for two
distinguished / only one distinguished / neither are respectively
-2T+(h-2)/T^2, -T+(h-1)/T^2, and h/T^2. Let T tend to infinity.
The lower bound holds under the bounded trace condition
sum_i ||z_i||^2 <= h(2k+h-1), by exp(x)>=1+x and
sum_{i!=j} z_i dot z_j = ||sum_i z_i||^2 - sum_i ||z_i||^2.
These do not establish a planar lower bound without a trace restriction.
The exploratory bounded-box numerical search (not a certificate and not proof)
found no counterexample for r=5 through 8 in the run; it approached the threshold.
Even an unrestricted auxiliary theorem would not dispense with relative projection
errors on the actual moving normal plane for n-k=4.

## Closed rank-two subcase: three uniformly positive-spanning dominant vectors
Suppose along a sequence in the h=2 auxiliary problem there are three anchor
vectors a_{i,t} with min_i ||a_{i,t}|| -> infinity. Suppose their normalized
directions converge to unit directions u_1,u_2,u_3 whose convex hull contains
0 in its interior. Then liminf E_t >= k(k-1).
Indeed take a subsequence with bounded E_t along the liminf; all pair scores
are bounded above by C=max(0,log sup E_t). The convex hull of the three
normalized anchor directions contains a fixed disk of radius c>0 for all
large t (alternatively min over unit y of max_i <u_i,y> is positive, and
perturbing the directions changes each support value by at most the perturbation).
Every residual vector x therefore satisfies c||x|| <= max_i <a_i/||a_i||, x>
<= C/min_i ||a_i||. Thus the k-1 residual vectors go to zero and their mutual
ordered contributions tend to (k-1)(k-2). For each residual x one anchor has
nonnegative score (the same disk gives this), so ordered cross contributions
are at least 2(k-1). All other terms are nonnegative. Adding obtains k(k-1).
This argument does not cover limiting anchor directions whose convex hull
has 0 on the boundary, especially hierarchically scaled or nearly antipodal
axes, nor four uniformly spanning anchors; it also gives no control of
original-code projection errors by itself.

## Closed rank-two subcase: four comparable dominant vectors
Suppose the norms of four anchors all tend to infinity with bounded ratio of
largest to smallest, and their normalized directions converge to four unit
vectors. Take a subsequence with bounded energy along the liminf (otherwise
the conclusion is automatic). Upper-bounded pair scores imply the four unit
limit directions have pairwise nonpositive dots, hence are an orthogonal
cross: every adjacent circular gap is at least pi/2 and they sum to 2pi.
Their convex hull contains a fixed disk about zero for all large t, implying
every residual x is O(1/min anchor norm). For each opposite anchor pair
(a,b), max(<a,x>,<b,x>) >= -o(1): the max of the two normalized scores is
at least half their sum, >= -||a/||a||+b/||b|||| ||x||/2; use bounded norm
ratio to return to the actual score. Thus each residual x contributes at
least 2-o(1) unordered units across its four anchor pairs. The anchors have
at least one pair with nonnegative dot, since four vectors in the plane
cannot be strictly pairwise obtuse (the same circular-gap argument, with
strict inequalities). The k-2 residuals tend to zero; unordered energy is
at least binom(k-2,2)+2(k-2)+1 = binom(k,2) in the liminf.
This does not cover arbitrary norm ratios, fewer divergent vectors, or
transfer back to the original code.

## Four dominant vectors with arbitrary norm ratios: closed
The comparability assumption above can be removed. Rotate fixed coordinate
axes to the two limiting axes (all equations below are unchanged by rotation).
Call anchors a,c the horizontal pair with a_x>0>c_x, and b,d the vertical
pair with b_y>0>d_y. Both |b_y| and |d_y| tend to infinity, as do |a_x| and
|c_x|. On a bounded-energy subsequence all pair scores are <= C, C>=0.
Choose positive weights summing to 1 so that the x coordinate of
w = lambda a + (1-lambda)c is exactly zero: lambda = -c_x/(a_x-c_x).
Then w dot b <= C and w dot d <= C by the bounds for the four cross pairs.
Consequently -C/|d_y| <= w_y <= C/b_y, so w->0 even at arbitrary scale ratios.
Likewise there is a convex combination v of b,d with v_y=0 and v->0.
Every residual x->0 from the fixed disk of the four unit directions and the
upper pair bounds. Since max(a dot x,c dot x) >= w dot x -> 0, and
max(b dot x,d dot x) >= v dot x -> 0, each residual contributes >=2-o(1)
unordered units through two distinct anchor edges. Among the anchors at least
one score is nonnegative because four strictly obtuse directions are impossible
in the plane. Thus the same lower bound binom(k-2,2)+2(k-2)+1=binom(k,2)
follows without any control of the ratios. In fact w and v alone give usable
quantitative opposite-pair losses provided coordinates with the required signs
are already fixed. Remaining auxiliary cases include bounded sequences,
only one or two divergent vectors, and three whose limit triangle is degenerate.

## All remaining unbounded planar cases: compactness reduction
After taking a bounded-energy subsequence, extract each vector either convergent
to a finite point or of norm tending to infinity with a convergent unit direction.
For every pair of divergent vectors their limiting directions are nonacute, so
there are at most four. The four-direction case is above. Here the dimensionless
base is binom(k,2) for unordered pairs.

* One divergent vector: take its limiting direction as x-axis. All k+1 finite
  limits have x<=0 because original pair scores have a common upper bound.
  Therefore their pair scores dominate those of their y coordinates. Apply the
  rank-one finite lower bound with k+1 scalars (tie-safe sign selector retaining
  binom(k,2) pairs of nonnegative total product). Apply exp>=1+score to the
  selected **actual** scores, which converge to the indicated pair scores.
* Two divergent vectors with nonantipodal directions: the k finite limits lie
  in their common polar wedge of width at most pi/2, so all their dot products
  are nonnegative. Use their k(k-1)/2 pairs.
* Two divergent vectors with antipodal directions: the k residual first
  coordinates converge to zero in the fixed limiting coordinate system.
  For each sufficiently large t, convex-combine the two divergent vectors
  to cancel the first coordinate exactly, giving w=(0,b_t). Every pair
  of residual scalar y coordinates differs from its actual score by o(1),
  uniformly in the finite residual set. Add the scalar b_t to make k+1 scalars.
  A selected pair containing b_t can be realized by choosing the larger
  physical score of the two divergent-residual edges; this score is
  >= b_t*y by convexity. Distinct selected pairs use distinct physical edges.
  Apply the rank-one selector to these varying scalars, then exp>=1+score.
  Total selected physical score is bounded below by -o(1), even if b_t diverges.
* Three divergent vectors with degenerate limit triangle: the circular gaps,
  all >= pi/2, must be pi, pi/2, pi/2; hence there is an antipodal pair a,c
  and a vertical direction. Rotate coordinates at each t so the single anchor
  b is (0,B_t), B_t>0, B_t->infinity. The k-1 residual limits have first
  coordinate zero from a,c, and second <=0 from b. Their mutual pair scores
  thus have nonnegative limits. Convex-combine a,c exactly to w=(0,v_t).
  Since both b-cross scores <= C, v_t<=C/B_t, with no asserted lower bound.
  If a residual's actual y>=0 then its score with b is >=0; otherwise the
  larger of its two horizontal anchor scores is >= v_t*y >= (C/B_t)*y = -o(1)
  because residual coordinates are bounded. Each residue provides one
  distinct anchor edge of energy >=1-o(1). The sum reaches binom(k,2).
  Three directions positively spanning the plane were already handled.

Consequently all unbounded sequences have liminf at least k(k-1) in ordered
energy. Together with the explicit upper construction this identifies the
limit at infinity. Any strict counterexample in the planar auxiliary problem
would force a finite global minimizer below k(k-1); excluding such minimizers
(or finding one) and transferring to physical moving projections remain.

## Five planar vectors: complete auxiliary (k=3) result
For five vectors, if three unordered pair scores are nonnegative use those.
Otherwise four strictly mutually negative planar directions are impossible,
so there must be exactly two nonnegative edges, disjoint. Denote them a1-a2,
b1-b2, with r the remaining point. In coordinates relative to r, all four
other vectors have strictly negative coordinate along r. All mixed a-b
scores are negative, hence perpendicular coordinates have opposite signs
across the two groups and the same signs within each group. Choose a,b with
minimum absolute perpendicular coordinate p,q in their group. Since internal
scores are at least the within-group products of perpendicular coordinates,
they sum to >= p^2+q^2. Meanwhile the selected mixed score is >= p q.
Thus the two inside scores plus twice the selected cross score are >=
(p+q)^2 >=0. The mixed score is negative, so the sum of three distinct
scores is also >=0. The candidate constant 6 follows from exp(x)>=1+x
on those three unordered edges and their reverses. Auxiliary upper is above.
Pure Lean proof theorem is planar_five_aux_ordered_energy_at_least_six.

## Relative projection bounds alone cannot transfer the five-vector theorem
This is a counterexample to a relaxed geometric step, NOT to the AWGN paper.
Let T→infinity and take t=1/T, A=T^6, B=T^2 and y=T^-3. In three dimensions
take the two huge anchors (±A,-At²/2,At), the two medium anchors
(0,±B,-Bt), and x=(0,y,0). Thus the coordinate discarded by orthogonal
projection onto the first two coordinates is at most t times the length of
the retained component for each vector; all distinct full scores have the
uniform upper cap 1. Eight unordered scores tend to minus infinity: inside
huge group -A²+(At)²+(At²/2)²; inside medium group -B²+(Bt)²; between
groups -3ABt²/2 and -ABt²/2; from each huge anchor to x, -T/2. The two
medium-to-x scores are ±1/T. Consequently full ordered exponential energy
tends to 4, below the planar value 6. To express the example as shrinking
centroids, divide all 3D and projected vectors by T^7 and scale their score
by s=T^14; this preserves all scores and relative error and makes every
unscaled centroid tend to 0. Any physical proof needs further affine or
decoupling constraints; a rank-two limit plus the rank-one style relative
error estimate is not sufficient by itself. An exact replay script is
verify_planar_five.py, and Lean checks the symbolic dot identities.

## Next bridge: exploit block-specific slack rather than a global norm envelope
In the real code, a centroid c_i uses positive weights and is orthogonal to
its own internal differences D_i. For i != j the available site cap U gives
each s_m=<c_i,v_{j,m}> <= U and q_j-weighted mean equal to <c_i,c_j>. Writing
U-s_m>=0 gives 0<=U-s_m <= (U-<c_i,c_j>)/q_{j,m}. In particular
|<c_i,v_{j,m}-v_{j,0}>| <= (U-<c_i,c_j>)/q_min, without replacing the slack
by U+M||c_i||. The single-hidden-axis example violates this strengthened
condition if the axis is a difference direction of the fifth block (the only
one with zero own normal coordinate), because its projected cross scores to
the huge anchors are small in unscaled units. This is not yet a general
physical transfer proof. Follow the per-block equations through the inverse
of the joint difference Gram; its limiting block diagonal and the site cap
are the extra constraints absent from the relaxed example.

### Cut estimate implied by the sharp slack bounds (next step)
For a partition S|T of the singular blocks put delta=max_{i in S,j in T}
(U-<c_i,c_j>) in unscaled units. Every mixed block of the difference Gram G
is O(delta) by the two-weight defect bound. So is every mixed dot between a
centroid in one side and differences in the other. Let B be G with mixed
blocks set to zero; the inverse of B and of G stay bounded because both
tend to the same positive definite block-diagonal limit. The identity
G^-1-B^-1 = G^-1(B-G)B^-1 implies the mixed blocks of G^-1 are O(delta).
For projected centroid error with one endpoint in each side, use
u_i^T G^-1 u_j, where u_i=D^T c_i. All u norms tend to zero, and the
off-side parts are O(delta). Expanding this quadratic over the two sides
gives O(delta*max_i ||u_i|| + delta*max_i ||u_i||^2) = o(delta).
This cut-relative error is stricter than the generic O(e^2||c_i||||c_j||)
envelope. It preserves a uniformly small perturbation compared with the
largest slack on the cut, not necessarily compared with each individual
slack. The remaining problem is to choose cuts across scale hierarchies
that jointly control the three selected pairs. It has not been formalized.
