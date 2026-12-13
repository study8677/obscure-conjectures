# Nineteenth diagonal: geometric lower bound and paper transfer

Fix \(k\ge3\), \(n=k+19\), \(M=2k+19\). For a tuple \(X\) of
\(M\) unit vectors in dimension \(n\), write
\(E_s(X)=\sum_{i\ne j}\exp(s\langle X_i,X_j\rangle)\); each
ordered pair is counted once. We prove that the infimum of this energy
tends to \(4k(k-1)\). The lower bound allows repeated sites, so also holds
when the sites are required to be distinct; the upper witnesses are
distinct. The exact proof, including the compactness, geometric
replacement and energy estimates used below, is in the pinned standalone
Lean sources.

## Compactification and orthogonal blocks

Write \(s=T^2\). If the asserted lower bound failed, there would be a
positive deficit and unit-vector tuples at \(T\) tending to infinity
with that deficit. The inequality \(e^u\ge1+u\) bounds every
off-diagonal scaled Gram entry from above. Take a subsequence converging
entrywise. The limiting Gram entries off the diagonal are nonpositive.
Form blocks by connecting sites of strictly negative limiting inner
product. Different blocks are orthogonal.

Within one connected block the Gram matrix is positive semidefinite
with off-diagonal entries nonpositive. Replacing a kernel vector by
its coordinatewise absolute value does not increase its quadratic form.
A nonnegative kernel vector with one zero has zeros on the neighboring
sites by its row equation, so it vanishes by connectedness. The kernel,
if nontrivial, is one-dimensional: two independent kernel vectors admit
a nonzero linear combination with a zero entry. Each singular block
therefore has one positive dependence. After normalizing its coefficients
to sum to one, none exceeds \(1/2\) by the triangle inequality.

Let \(k+d\) count singular blocks, \(e\) be their total excess size
over two per block, and \(b\) count regular sites. Thus
\(2d+e+b=19\) and \(d\le9\) (the rank is \(M-k-d=n-d\)).
For \(d\ge2\) with regular sites, the exact finite-scale projection
reduces to smaller gaps from 4 through 18. This uses the inverse of a
uniformly positive definite regular Gram frame. Its entrywise nonpositive
off-diagonal approximation has a nonnegative inverse; the scaled Gram
score bound controls the perturbation of that inverse. A regular site
cannot be removed simply by dropping coordinates of its limiting vector.
The dispatcher includes direct treatment of \(d=0,1\) and the earlier
all-singular ranks 2 through 4; all-singular ranks 5 through 8 are closed
in the lower-rank imported modules.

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

## All-singular residual rank nine

When \(d=9\), the identity \(2d+e+b=19\) leaves two cases. If
\(b=1\), then \(e=0\), and the finite-scale regular-frame projection
proved above reduces to gap 18. If \(b=0\), then \(e=1\): exactly one
original singular block has three sites, and all other original
singular blocks have two sites. The proof uses the normalized positive
kernel weights for the triple; it does not replace them by pair weights.
Instead of
moving single sites, work with their finite-scale weighted centroids
and a common physical normal frame. For distinct original blocks
\(A,B\) and their dependence weights \(\alpha,\beta\), write \(z_{ij}\)
for the scaled Gram score. For any nonnegative tangent potential
\(\phi\ge 1+\mathrm{id}\), the estimate is
\[
 \sum_{i\in A,j\in B}\phi(z_{ij})
 \ge 4\sum_{i\in A,j\in B}\alpha_i\beta_j\phi(z_{ij})
 \ge 4\left(1+\sum_{i\in A,j\in B}\alpha_i\beta_j z_{ij}\right).
\]
The first inequality follows from \(4\alpha_i\beta_j\le1\).
For a pair of effective labels with disjoint original-block supports,
repeat the inequality with the added convex weights on the two supports.
An original ordered cross-block summand belongs to at most one ordered
pair of effective labels; terms outside the supports are nonnegative.
Hence \(k\) labels with pair scores at least \(-\eta\) give at least
\(4k(k-1)(1-\eta)\). The projected extreme-rank cases
are disposed of before the unsaturated multi-cover census. In that
census let \(q\) be the number of compact groups, \(a\) the sum of
their positive ranks, \(b\) the raw singleton count and \(h=a+b+q\).
The inequalities \(a+b<9\), \(2\le q\le a\) give 84 tuples.
The Lean dispatcher eliminates all but \(a=q=3\) and \(2\le b\le5\)
using the earlier rank and height reductions. For clarity, the surviving
branch has \(8\le h\le14\), \(a+b<9\), and the following exclusions
accumulated by the reduction chain:

| Family | Excluded conditions |
|---|---|
| Pure rank and high tails | \(a=8,b=0\); \(a=7,b\le1,q+b\ge3\); \(a=6,b\le2,q+b\ge3\); \(a=5,q+b\ge4\); \(a=4,q+b\in\{5,6,7,8\}\) |
| Small heights | \((h,q,b)\in\{(7,2,2),(7,3,0),(8,3,0),(8,3,1),(8,2,2),(8,4,0),(9,4,0)\}\) |
| Two covers | \(q=2,b=0\); \(q=2,b=1,h\le8\); \((a,q)=(2,2),4\le b\le6\); \((a,q)=(3,2),3\le b\le5\) |

To check the last inference, first \(a\le8\). For \(a=6,7,8\)
the budget leaves only the listed high-tail cases, except \(q=2,b=0\).
For \(a=5\), either \(q+b\ge4\) or the two-cover and minimum-height
cuts apply. For \(a=4\) one needs \(q+b\ge4\) to reach \(h\ge8\).
The case \(q+b=4\) is one of the three excluded \(h=8\) triples.
For \(a=2\) there are exactly two covers, and the height lower bound
implies \(b\ge4\). For \(a=3,q=2\) it implies \(b\ge3\).
Thus only \(a=q=3\) is left, with \(b\ge2\) from the height lower bound
and \(b\le5\) from the budget. Since each cover has rank at least one,
all three ranks are one. The case table is dispatched in the exact
imports of `AWGNNineteenthRankNineComplete`. The finite census script
replays the integer counting independently; it is not a substitute for
the geometric elimination.

In the last family each of the three groups has rank one. The compact
normal argument gives either a sized target configuration with the
required ordered edge count, or a minimal positive circuit of zero
weight heads and raw labels. In such a circuit, deletion of one head
leaves an independent list of rays. Positivity and the nonpositive
exterior products imply orthogonality of every circuit ray to exterior
heads. This is the algebra that permits a group fusion, but does not by
itself produce a finite-scale configuration.

For the physical fusion, follow the actual compact clocks, take positive
weighted atom groups and carry forward their calibrated normal probes.
The normalized positive dependence adds one independent normal for each
dropped macro group, plus one for each consumed raw guard. A relative
score estimate bounds the mixed Gram entries of the new and retained
groups on the common clock. Exterior trace orthogonality is propagated
as part of the state. The compiler checks those physical conditions for
ordinary covers, historical groups, and raw singleton guards, rather
than assuming that any formal positive dependence can be merged.

The three-history state records the atom sets \(A_1,A_2,A_3\), their
normal-probe lists \(E_1,E_2,E_3\), and the list of \(g\) unused raw
guards. The atom sets are nonempty, injective and disjoint from each
other, the guards and the finite labels. Each \(E_i\) is independent;
the three spans are mutually orthogonal and orthogonal to the base
frame, unused raw guards, and finite labels. All groups have exactly
the same observation schedule. With \(e_i=|E_i|\), the invariant is
\[
 e_1+e_2+e_3+g+B=9.
\]
Here \(B=6-b>0\) when the original three-cover reduction enters this
recursion, so the target \(3+f-B\) equals \(f+h-9\), with \(h=6+b\).

If the sampled state already gives a sized witness, return it. Otherwise
let \(p\) be the number of historical heads with positive circuit
coefficient. A circuit from the residual state has \(1\le p\le3\).
When \(p=1\), its nonzero historical head cannot cancel by itself,
so a positive number \(c\) of raw guards are consumed. Appending their
independent probe vectors increases that head's probe count by \(c\)
and reduces \(g\) by \(c\), leaving \(B\) and the target unchanged.
The other head schedules are restricted to the same subsequence.
The guards left over are orthogonal to the added probes by the support
equation and the nonpositive exterior products. This is the strictly
decreasing branch in induction on \(g\).

When \(p=2\), the positive support selects the two active heads and
not the third. If the circuit consumes \(c\) raw guards, the fused
normal frame has the sum of the two original probe counts plus \(c+1\).
The untouched probe count and \(g-c\) guards are unchanged, so
\(B\) becomes \(B-1\) and the number of heads becomes two.
Both sides of the target formula stay equal:
\(2+f-(B-1)=3+f-B\). The two-history terminal produces an effective
witness for this target. When \(p=3\), fusion adds \(c+2\) probes,
leaving one head and the same target. Independence and the ambient
rank bound ensure there is enough budget for the absorbed directions.
If a previously ordinary head is activated disjointly, restricting
the schedules and adjoining its independent probes gives the
three-history state above; no new unbounded branch is needed.

The exact physical updates used in these cases occur in the named
terminal lemmas of the Lean assembly. The final three-cover energy
bridge passes the sized, two-macro, or one-macro witness to the
corresponding weighted-energy lemma. In all three cases the target
is \(2+f-(5-b)=f+h-9=k\); the pair-score tolerance can be made as
small as required along the selected subsequence. The convex estimate
above gives the claimed \(4k(k-1)-o(1)\) lower bound.

## Upper construction

For g=19 and h=s^(-2/3), put P=gh^2 and F=(g-1)h^2. Use two vectors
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

## Optimal packing correlation and the paper's error limit

The undeformed configuration consisting of $k$ signed axes and 19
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
