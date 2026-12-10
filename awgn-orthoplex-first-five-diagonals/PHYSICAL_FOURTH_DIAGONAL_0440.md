# Fourth diagonal physical progress
For n−k=4 the limiting connected nonpositive Gram split can have k, k+1 or
k+2 singular blocks. The first two branches are covered by the existing
rank-zero and rank-one physical lower bound. In the third, all sites are used
by singular blocks, each of size exactly two; their limit is antipodal.
This follows from M=2(k+2) and the lower bound of two sites per singular block.
The Lean modules AWGNFourthDiagonalStructure and AWGNPackingPairLimits encode
these arguments.

For two original unit vectors per block, c_i is the arithmetic midpoint and
a_i half the difference. Then c_i⋅a_i=0 exactly. The four scores s(c_i±a_i)⋅
(c_j±a_j) have average C_ij=s c_i⋅c_j. If the four original scores have upper
cap K, each of |s c_i⋅a_j|, |s a_i⋅c_j|, |s a_i⋅a_j| is <= K−C_ij, by
summing the two expressions of each sign. These are stronger than the crude
norm-relative bounds. The ordered sum of tangent terms from any three
different unordered block pairs is >=24+8 sum C_ij; all unused site weights
are nonnegative.

For k=3 and otherwise unrestricted bounded T*c_i with s=T², pass to a limit.
Cross cap and the bounded midpoint scores show T*c_i⋅a_j ->0 for i≠j;
self is exactly zero. Thus the midpoint limits are in the two-dimensional
orthogonal complement. Use the fixed triple provided by the five-planar-vector
lemma and lift to ordered site energy, obtaining liminf >=24. The formal
theorem assumes canonical limiting axes, a fixed choice of orthonormal
coordinates, and proves the bounded-box case directly by subsequence
compactness. It does not handle general k, unbounded scaled midpoints, or
the normalizing probability comparison.
Independently, the right-hand variational bound of the original conjecture
now holds formally for every gap g>=1. The same explicit rational family works:
for n>=max(8,16*g), a=1/n², one has g*a<=1/16, all non-leading scores are
<=−a/2, and leading scores are in [0,4*g*a²]. Use n³<=s<(n+1)³. The arbitrarily
large-gap statement is fully quantified in Lean, while the independent script
checks a finite family through gap 72. The published normalized-error transfer
is an explicit hypothesis in the paper-facing corollary.

## Remaining scale regimes, analytic ideas only
For exactly one divergent midpoint at square-root scale, each other midpoint
limit is in the same normal plane: dividing the cap K−C_ij by T gives o(1) for
bounded midpoint i even if j diverges, since the *unscaled* c_j goes to 0.
The divergent direction is also normal by dividing by T times its scaled norm.
The four finite limits lie in the divergent direction's opposite halfplane,
so choose three via a rank-one signed tangent selector on the transverse
coordinate; the longitudinal products are all nonnegative. Similarly two
divergent directions not opposite give a polar wedge of width <=pi/2
containing the three finite limits, so their three dots are nonnegative.

Approach for two opposite divergent directions (not formal, check estimates):
Let X_i=T*c_i and A_i=||X_i|| for the two heavy anchors a,b. With G the axis
Gram and v_i=(a_j⋅X_i)_j, projection correction is v_i^T G^-1 v_r. G^-1
stays bounded. For a heavy anchor a, its own slot is zero, its slots at
finite blocks are O(A_a/T)=o(1), and its lone heavy slot is O(A_a*A_b/T).
For finite r, its slots at finite blocks are O(1/T), while heavy slots are
bounded by (K−C_ar)/T and (K−C_br)/T. Thus the error for pair (a,r) is
bounded by O(A_a*A_b/T²) times the sum of both slacks plus o(1). Form the
convex combination of projected opposite anchors that cancels their common
axis. Its weights λ,1−λ have ratio ≍A_b/A_a. Weight the two error bounds:
the potentially enlarged factors become O(A_a²/T²) and O(A_b²/T²), both
o(1). The projected average P then differs from actual weighted average U
by o(1)*(1+K−U), where U<=K. In particular P is uniformly capped; if the
surviving perpendicular coordinate of the combined projected anchor diverges,
the finite limits are forced to have one sign, giving three good physical
residual-residual pairs. If that coordinate remains bounded, all P are bounded,
U>=P−o(1), and the finite scalar rank-one selector applies to the combined
anchor plus the three finite limits. A selected combined-anchor edge is
replaced by the better physical edge, >=U. This would close two divergent
midpoints after writing all asymptotic bounds and selection rigorously.
Cases of 3 or 4 divergent midpoints, especially with different scales,
still require the sharper block/slack analysis.

### Three divergent directions positively spanning the plane (analytic extension outline)
At bounded total energy let P_i be projections of X_i onto the moving normal
plane, and A_i=||X_i||, N_i=max(1,A_i). The axis Gram G has diagonal
1-A_i²/T² and off-diagonal bounded by (K−C_ij)/T², hence
|(I-G)_ij|<=C*N_i*N_j/T². In a fixed number of blocks, the entrywise
Neumann expansion shows |(G^-1-I)_ij|<=C'*N_i*N_j/T²: bound each power
by (C/T²)^m N_i N_j*(sum N_l²)^(m-1) and use N_l/T->0.
Suppose there are exactly three divergent vectors and their normalized
limits form a triangle containing 0 in its interior. Each such vector
has projected norm asymptotic to A_i (the cross cap implies
|v_{ij}|/A_i=O(N_j/T)+O(1/(T*A_i)) where v_{ij}=<X_i,a_j>).
Choose positive convex weights λ_i with sum λ_i P_i=0. Because the unit
projected triangle contains 0 uniformly in its interior, its barycentric
weights stay bounded away from zero, so each λ_i*A_i is comparable to one
common H, with H/T->0. Then for V=sum_i λ_i v_i,
|V_l|=O(H*N_l/T) for every l, and the same pointwise bound holds after
multiplying by G^-1, by its entrywise estimate.
For a residual r, the score difference between the weighted actual and
projected anchor sums is V^T G^-1 v_r. At finite l the two factors give a
total O(H/T²)=o(1), since |v_{rl}|=O(1/T). At a heavy l use
|v_{rl}|<=(K−C_rl)/T. Its coefficient O(H*A_l/T²) is
λ_l*O(A_l²/T²), so the full weighted score error obeys
o(1)+o(1)*sum_l λ_l(K−C_rl). Absorb it as in the two-anchor case to get
weighted actual score >=−o(1), because weighted projected score is exactly
zero. Each of the two bounded residues thus has an actual anchor edge
>=−o(1). Their mutual limiting score is zero: each residual limit must lie
in the polar of the three limiting anchor rays by the common cap, so is
zero. This would give the required three edges. Geometry and analytical
compact extraction still need to be written/checked formally.
