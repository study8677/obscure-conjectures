# The seven-dimensional fourth diagonal: the multiscale paired branch
Research proof, 2026-12-10. This is a mathematical branch argument for
`k=3,n=7`, not a claim of a complete Lean proof or full parameter coverage.
No probability transfer is reproved here.

## 1. Data and pair inequalities
Suppose a sequence of ten unit sites has bounded ordered soft energy at
scale s=T²→∞ and its limiting Gram split is the saturated branch. All
five limiting blocks are antipodal pairs. Label the sites c_i±a_i, where
c_i is their arithmetic mean and a_i is their half-difference. Then
c_i⋅a_i=0, ||a_i||²+||c_i||²=1, c_i→0, and the a_i limit to five
orthonormal vectors. Define X_i=T c_i, C_ij=X_i⋅X_j. The four cross-site
scores from distinct blocks have average C_ij, and each is ≤K for a
fixed K≥1 (exp(x)≥1+x and all other summands are nonnegative).
Put D_ij=K−C_ij≥0 (i≠j). Taking the two sums of each appropriate sign
among the four site scores gives
`|a_i⋅a_j|≤D_ij/T²`, `|X_i⋅a_j|≤D_ij/T` (and its transpose).
For i=j the latter is exactly zero. These are true of the actual sites.

Let A_i=||X_i||, N_i=max(1,A_i), G_ij=a_i⋅a_j, H=I−G, and
(v_i)_j=X_i⋅a_j. Uniformly in our finite index set,
`N_i/T→0`, `|H_ij|=O(N_i N_j/T²)`, and
`|(v_i)_j|=O(N_i N_j/T)`. Above, for distinct i,j, one may keep the
sharper D_ij/T² or D_ij/T. The independent a_i span a moving subspace
whose normal plane has dimension 2. Write P_i for the orthogonal
projection of X_i onto the normal plane. Direct projection algebra gives
`C_ij−P_i⋅P_j=v_iᵀ G⁻¹v_j`.
The inverse exists eventually, since G→I. Moreover,
`|(G⁻¹−I)_ij|=O(N_i N_j/T²)`: use the Neumann series and bound
`|(H^m)_ij| ≤ (C/T²)^m N_i N_j (Σ_l N_l²)^(m−1)`, a geometric majorant
whose ratio tends to zero. This also proves the elementary profile rule
`|b_l|≤O(h N_l/T) ⇒ |(G⁻¹b)_l|≤O(h N_l/T)`, for any h≥0.

After a subsequence, every X_i either has bounded norm and converges
or tends to infinity in norm. Call these finite and heavy blocks.
A finite limit is normal: for each j, the exact cap gives
`|X_i⋅a_j|≤K/T+A_i A_j/T→0` (with equality zero for its own axis).
For a heavy X_i, its transverse part divided by A_i also tends to zero
by the same estimate divided by A_i. Thus ||P_i||/A_i→1 for heavy i.
Choose orthonormal coordinates in the moving normal planes tending
to fixed normal coordinates; this follows by projecting a fixed
orthonormal basis for the limiting normal plane and applying two-step
Gram–Schmidt. Extract limits of all normalized heavy P_i. For two heavy
indices, C_ij≤K implies their limiting rays have dot ≤0, since the
normalized projection corrections tend to zero. There are at most
four such rays on a circle, as successive gaps are at least π/2.
If four occur they form an orthogonal cross. A finite limiting midpoint
has dot ≤0 against every limiting heavy ray, by the same cap divided
by the heavy norm. All limiting statements below apply to a subsequence
whose energy tends to its liminf; extracting further is harmless.

## 2. Transfer estimates with different heavy scales
Call a heavy group balanced if it is assigned positive weights α_i
summing to one and α_i N_i ≍ h uniformly within the group. Here ≍ means
two-sided constants independent of the sequence step, and h is one
common effective norm scale, e.g. the minimum group norm (comparable
choices are equivalent). For such a group put
`P_A=Σ_{i∈A}α_i P_i, b_A=Σ_{i∈A}α_i v_i, g_A=G⁻¹b_A`.
Then `|(b_A)_l|,|(g_A)_l|=O(h N_l/T)`. For l outside A there is the
sharper input `|(b_A)_l|≤E_l/T` with `E_l=Σ_{i∈A}α_i D_il`.

First suppose all heavy blocks are partitioned into two disjoint
balanced groups A,B with scales h,b, weights α,β, and remaining blocks
F finite. Put `E=Σ_{l∈B}β_l E_l`.
The equation `g_A=b_A+H g_A`, for l in B, gives
`|g_{A,l}| ≤ O(E_l/T+h N_l/T³)+(C N_l/T²) Σ_{j∈B}N_j |g_{A,j}|`.
Indeed the H-to-A contribution uses `|H_lj|≤D_lj/T²` and
`|g_{A,j}|=O(h N_j/T)`; it is `O(E_l/T) max_{j∈A}(N_j²/T²)`,
by balance. The contribution from finitely many j∈F is O(h N_l/T³);
the B term is the generic rank-profile bound.
Multiply by N_l and sum, then absorb the factor
`C Σ_{l∈B}N_l²/T²=o(1)` to obtain
`Σ_{l∈B}N_l|g_{A,l}| = O(Σ_{l∈B}N_l E_l/T + h Σ_{l∈B}N_l²/T³)`.
Using `N_l E_l≤O(N_l²/b) β_l E_l`, the B part of
`g_A⋅b_B` is at most o(1)E+o(1) in absolute value (the source factor
is O(b N_l/T); hb/T²→0).
At l∈A, use `|g_{A,l}|=O(h N_l/T)` and
`|(b_B)_l|≤Σ_{j∈B}β_j D_jl/T` to get o(1)E; at finite l, the
bound O(hb/T²) is o(1). Thus
`|U−P_A⋅P_B|≤o(1)(1+E)`, where `U=Σ α_i β_j C_ij=K−E`.       (1)

If E=O(1), then `|g_{A,l}|=O(N_l/(bT))` for l∈B: substitute the
summed estimate in the pointwise inequality, use
`E_l≤E/β_l=O(N_l/b)`, and `hb/T²=o(1)`. For any j∈B,
`|Σ_{i∈A}α_i C_ij−P_A⋅P_j| = o(N_j/b)`.               (2)
To see this, bound `|g_A⋅v_j|` over A by o(E_j), over B by
`O(N_j/b) Σ_{l∈B}N_l²/T²`, and over F by O(h N_j/T²).
For any finite r, writing U_r=Σ_{i∈A}α_i C_ir, we also have
`|U_r−P_A⋅P_r| = o(1)(1+K−U_r)`.                       (3)
Over A this again uses the sharp cap and balance; over B it is
`O(Σ_{l∈B}N_l²/(b T²))=o(1)`; over F it is (O(h/T²)) because
both r and l are finite. If there is no group B (A is all heavy),
(3) holds directly with the B sum absent. If B is a singleton `{j}`
and E is not bounded, the pointwise inequality nonetheless gives
`|g_{A,j}|≤O(E/T+h N_j/T³)` by absorption in that one coordinate.

We use repeatedly the following scalar observations. If U≤K and
`|U−P| ≤ η(1+K−U)` with η→0, then `P≤K+η`. Whenever P is bounded
below, this also implies U≥P−o(1), by moving the term −η U to the
left of the upper inequality for P. Similarly (1) gives E=O(1)
whenever P_A⋅P_B is bounded below, and then U=P_A⋅P_B+o(1).

## 3. Finding three different unordered pairs with total score >= -o(1)
* **Zero heavy:** all five midpoint limits are in the plane. The
  five-vector auxiliary selector yields a fixed three-edge choice
  with nonnegative limiting score.
* **One heavy:** the four finite limits lie in a closed half-plane.
  Decompose into the coordinate in its normal direction (all same
  weak sign) and the tangential scalar. The rank-one tangent selector
  on four scalars provides three pairs with nonnegative sum. The
  additional normal products for these pairs are nonnegative.
* **Two heavy, nonopposite:** the common polar cone of their
  nonacute, nonopposite limiting rays has aperture at most π/2.
  The three finite limits in the cone have all mutual products ≥0.
* **Two heavy, opposite:** take a convex combination P_A of projected
  anchors canceling the coordinate along their limiting axis.
  The weights are balanced because the canceled coordinates have
  magnitudes ≍N_i. The combined vector is (0,w). By (3), with no B,
  each projected score `w y_r` is uniformly capped. If w diverges
  in absolute value along a subsequence, all three finite limiting y_r
  have the sign opposite to w (or zero); their first coordinates are
  zero from the opposite-ray cap. Their mutual products suffice.
  Otherwise extract a finite w limit. Apply the scalar rank-one
  selector to w and the three limiting y's. Selected edges between
  finite vertices converge to their scalar products. Each selected
  edge from w to r can be replaced by the better actual edge from
  either anchor to r: it is at least U_r≥w y_r−o(1) by (3).
  These choices do not duplicate an unordered edge.
* **Three heavy, full positive span:** their limiting unit rays form
  a triangle containing zero in its interior. Choose a convex
  combination of the actual P_i with sum zero. Its weights are
  balanced: the barycentric weights of their unit triangle are
  uniformly positive, so rescaling to the actual lengths makes
  α_iN_i comparable. Apply (3) with no B to obtain each finite
  residual's weighted physical score ≥−o(1), and select the better
  corresponding anchor edge. Both residual limits are zero because
  they lie in the polar of the spanning rays. Their mutual edge and
  the two selected anchor edges suffice.
* **Three heavy, degenerate triangle:** with all mutual ray products
  ≤0, the limiting circular gaps are π,π/2,π/2. Call the opposite
  pair A and the single remaining anchor j, group B={j}. Use moving
  coordinates with P_j=(0,B_0), B_0>0, and let (0,w) be the balanced
  combination of the opposite pair that cancels horizontal coordinate.
  Here b≍B_0, |w|=O(h). The two finite limits have zero horizontal
  coordinate and both vertical coordinates ≤0, so their mutual
  limiting product is nonnegative.
  If w≥0, (1) gives E=O(1), w=O(1/b) since U≤K; (3) gives one
  anchor edge ≥−o(1) for each residual.
  Otherwise w=−W<0; (1) gives E=O(1+W B_0). Mix the convex combination
  A and anchor j with weights θ=B_0/(B_0+W) and γ=W/(B_0+W), so
  their projected sum is zero. Let `g=θ g_A+γ G⁻¹v_j`. For l∈A,
  `|g_l|=O(θ h N_l/T)` because γ N_j=O(θ W)=O(θ h). For finite l
  the bound is O(h/T). At j, the singleton estimate just after
  (3) gives
  `θ |g_{A,j}|=O(θ/T+γ N_j²/T+θ h N_j/T³)`.
  The diagonal input `(v_j)_j=0`; hence by the entrywise inverse
  estimate `|(G⁻¹v_j)_j|=O(N_j²/T)·o(1)`.
  Multiply these estimates by v_r for a finite r. Over A,
  division by the corresponding weight θ α_l costs only
  O(N_l²/T²)=o(1). Over j, the term γ N_j²/T times
  `D_rj/T` costs o(1) relative to γ D_rj; the remaining terms
  θ/T and θ h N_j/T³ contribute o(1) absolutely, since
  `D_rj=O(N_j)` and h/T,N_j/T→0. The finite components
  contribute O(h/T²)=o(1). Thus the error between the combined
  actual score against r and its zero projected score is
  o(1)(1+weighted slack). Absorb, and choose one actual anchor
  edge ≥−o(1) per residual. Together with their mutual edge this
  is the required triple.
* **Four heavy:** name the two opposite pairs A,B. In fixed limiting
  orthogonal coordinates, let the balanced combination P_A cancel
  the horizontal coordinate and P_B cancel the vertical. Then
  P_A⋅P_B=0 exactly. Equation (1) gives E=O(1), U=o(1), so one
  cross edge between A and B is ≥−o(1). Since
  `|Σ_i α_i C_ij|≤O(N_j/b)` for j∈B (their weighted deficits
  sum to the bounded E), (2) gives `|P_A⋅P_j|=O(N_j/b)`.
  The vertical coordinate of each P_j is ≍N_j in magnitude, so
  the vertical P_A is O(1/b). The horizontal P_B similarly
  tends to zero. Apply (3) to the one finite residual from each
  group to find one A-residual and one B-residual edge ≥−o(1).
  These two and the cross edge are distinct.

The rank-one selector used above is the signed scalar selector: separate
nonnegative and negative groups; within-group pairs are kept, and
cross-group pairs are kept only after removing each sign group's largest
magnitude. For four scalar labels this keeps exactly three if both groups
are nonempty, with nonnegative sum from the scalar max-sum inequality;
when only one sign occurs any three work. The project's pure Lean
signed_nonempty_groups_selection formalizes this rule.

## 4. Consequence and limits
Each retained block pair produces four original cross-site pairs whose
scores sum to four times its midpoint score. Their reversals are all
different as well. exp(x)≥1+x and exp(x)≥0 thus give ordered energy
≥24+8 times the sum of the three midpoint scores. The case analysis
reaches liminf≥24 for the saturated branch, including diverging scales.
Combining the two previously formalized rank branches and the explicit
upper (and packing shift zero) gives the original seven-dimensional
geometric limit (4·3·2=24), as a mathematical argument. The comparison
to actual normalized ML error still invokes the published transfer theorem.
The seven-dimensional geometric proof is now formalized; see
PROOF_N7_K3.md for the checked end-to-end statement and the published
receiver transfer. The original all-parameter conjecture is not resolved.

### The unbounded part extends to every fourth-diagonal k
The error estimates in Section 2 use only a fixed finite number of blocks.
With k+2 antipodal blocks, the same unbounded geometry has at most four
heavy blocks. In the one-heavy and opposite two-heavy cases the scalar
selector operates on exactly k+1 labels, giving binom(k,2) retained pairs.
For nonopposite two-heavy there are k finite vertices. In either three-heavy
configuration there are k−1 finite vertices: retain their binom(k−1,2)
mutual edges plus one anchor edge per vertex. For the four-heavy configuration
there are k−2 finite vertices, all tending to zero because the ray cross has
zero polar. Retain their binom(k−2,2) mutual edges, two separate anchor edges
per vertex, and the one inter-group edge. Their count is again binom(k,2).
The aggregate lower bound is 8*binom(k,2)=4k(k−1). The fully bounded paired branch for general k now has a formal planar
selector and physical lower bound; see PLANAR_SELECTOR_GENERAL.md.
The general unbounded branches are not yet fully formalized.

### Replaying the finite support
`python scripts/verify_multiscale_physical_projection.py` constructs true
rational unit codes with anisotropic paired perturbations and independently
recomputes axis-Gram inverses, projected dot products and the finite
transfer budgets for the three- and four-heavy branches. It also checks
weighted inverse-entry and target-row/dot bounds on exact rational systems.
Its loops are finite fixtures; the proof of the limit is the analytic
case split, not extrapolation from those tests. The core finite row,
rank-profile inverse and target-group/dot estimates are in
`AWGNMultiscaleRowBudget.lean` and `AWGNMultiscaleTargetGroup.lean`.
Lean verifies the zero-heavy, one-heavy, both two-heavy branches and the
nondegenerate positively spanning three-heavy branch under canonical-limit data.
The opposite-two proof is in `AWGNOppositeBranchClosed.lean`; the dispatcher
`AWGNTwoRayDispatch.lean` also derives eventual axis/head invertibility.
The fixed perpendicular tail (−q,p) of a nonzero limiting ray (p,q) is
lifted through the moving normal graph. Balanced weights cancel the functional
p*tail₀+q*tail₁ exactly. If D=p²+q², the fixed limiting perpendicular
vector has squared norm D, so the limiting residual pair products carry the
factor D; it must not be dropped when the ray is unnormalized.
`python3 scripts/verify_opposite_fourth_diagonal.py` checks 1,728 exact
moving-normal cancellations with four projected scores per fixture, 2,401
four-scalar inputs with all eight lifts for the selected unordered edges,
and 972 exact relative-error absorption inputs. It does not check the
asymptotic extraction, which is proved in Lean, or the full conjecture.
For k=3 these three steps are now formalized; the historical test
counts above are not checks of the general unbounded branches.

### Explicit finite selector arguments
For the scalar selector, let p and q be the two sign-group maxima in
magnitude, and X and Y the sums of the rest of their respective groups.
Since Σ x_i²≤pX and Σ y_i²≤qY, the kept sum is at least
(pX+X²+qY+Y²)/2−XY=(X−Y)²/2+(pX+qY)/2≥0. If there are k+1 scalar
labels with both signs, exactly k pairs are dropped, leaving binom(k,2);
if one sign occurs the desired number of pairs can be picked freely.

For five planar vectors, suppose fewer than three unordered scores
are nonnegative. Every induced four-vertex subgraph must contain a
nonnegative edge, since four directions cannot be strictly mutually
obtuse in a plane. There are therefore exactly two such edges and
they are disjoint (otherwise omit their common endpoint; with zero or
one edge there is still a four-set avoiding all). Label them a₁a₂ and
b₁b₂ with fifth vector r. Relative to a unit longitudinal direction along
r, all four others have strictly negative longitudinal components.
Every mixed a-b score is negative, hence their transverse components
have opposite signs across groups and the same signs within each group.
Choose an a and b of minimum absolute transverse components p and q
in their groups. The two inside scores sum to at least p²+q², and
a⋅b≥pq. Thus their sum plus twice a⋅b is at least (p+q)²≥0.
As a⋅b<0, adding it just once keeps the sum nonnegative. These are three
different unordered pairs as required.
