# The six-vertex smaller side is impossible

Use the [weighted degree fourteen reduction](../2026-12-07-order-324-42-43-six-side-degree-fourteen/PROOF.md). In the 324-order degree-42/43 row, suppose the large ordinary bipartite base has sides X of size s and Y of size six, with N edges. Every mark is positive, each low has at most two marks, base degrees are even, and weighted degrees are 14 on X and 31 on Y. The 53 surviving (s,N) pairs have 22≤s≤31. The X sites are partitioned into 2–6 groups of sizes at most 13, each group consisting of sites with identical projection into the 36-eigenspace of the frame.

## Integer profiles of the groups

In full base coordinates let T be the sum of outer products of the base edge incidence vectors and the low integer mark vectors. On the host incidence span, the actual full frame F compresses to T: the alternating gauge correction vanishes when dotted with a vector in that span. This also gives F on the host span after projecting its output back into that span. On either side T's diagonal is the weighted degree. Its X off-diagonal is 1 within each group and 0 across groups. For i,j in the same X group, the contrast e_i−e_j belongs to the 13-eigenspace of F (it is perpendicular to P and has zero projection into the 36-eigenspace). Consequently (T−13I)(e_i−e_j) is a multiple of the alternating vector σ spanning the orthogonal complement of the host incidence space in the base coordinates. Its X coordinates all vanish by the diagonal and group shape just described. Hence it vanishes also on Y. Thus every row of the cross block of T within a given X group is the same nonnegative integer vector w of length six.

For a group of size m let r be the sum of w's coordinates and let d be the largest even integer not exceeding its number of positive positions. Each site is incident with at most d base edges; connectivity and even degree give d∈{2,4,6}. At an X site the diagonal contribution 14 is the sum of its host degree and its mark count. Of these contributions, m−1 come from its two-X pairs. Every host edge and every cross-mark pair contributes one to r, so r≤15−m, and d≤r. The total group-weighted degree capacity Σ md is at least N. The sum Σ mr counts N host edges plus the number of lows marked on both sides. The latter is at most the total Y mark count 186−N. Therefore Σ mr≤186.

## Different groups must have distant profiles

Write E for the projector into the 36-eigenspace of F and let A be the five-dimensional mean-zero space supported on Y. Both A and every X contrast are perpendicular to the 45-eigenvector P. On A the quadratic form of 23E equals that of F−13I and hence that of 18I+C, with C the zero-diagonal matrix of the Y-pair multiplicities in {0,1,2}.

For any y in A, let h be the sum of its positive entries (also minus the sum of its negative entries), with sign counts a,b. Ignoring nonnegative same-sign terms, yᵀCy≥−4h². If y is nonzero then ||y||²≥h²(1/a+1/b) by Cauchy–Schwarz; because a+b≤6 and ab≤(a+b)²/4, this gives h²≤(3/2)||y||². The bound also holds for y=0. Thus 18I+C has form at least 12I on A.

The map J from A into the 36-eigenspace given by √23 times E is invertible, since both spaces have dimension five and J*J≥12I. Hence JJ*≥12I as well, for example by equality of the positive squared singular values. For x=e_i−e_j across two distinct X groups, ||√23 E x||²=2. In base coordinates, the centered profile difference between their integer Y rows is J*(√23 E x): pairing with any y in A gives xᵀT y=xᵀ(F−13I)y. Thus its squared length is at least 24.

## Finite contradiction

For fixed (d,r), any nonnegative six-vector of sum r with at least d positive integer entries has centered distance from another such vector bounded using the extreme profiles (sorted in increasing order)
`[0]*(6-d) + [1]*(d-1) + [r-d+1]`.
To see this, take a vector with q≥d positive entries. On its fixed support it is a convex combination of profiles with one entry r−q+1 and all other supported entries one (subtract the vector of ones on that support and distribute the surplus). A profile of this form on q>d positions is itself a convex combination of two permutations of the analogous profile on q−1 positions: on the concentrated entry and one support entry equal to one, replace the pair (r−q+1,1) by a convex combination of (r−q+2,0) and its reversal. Repeating the argument yields the stated extreme profiles. Squared distance after centering is convex separately in its two inputs; it is maximized among extreme profiles. For fixed sums, sorting them in opposite directions minimizes their inner product by the rearrangement inequality, so maximizes the distance. Therefore two group types must have
`6 Σ_i (extreme_i − reverse(extreme')_i)² − (r−r')² ≥ 144`.

Enumerate the unordered partitions of s into 2–6 group sizes in [1,13]. Assign types (d,r) with d∈{2,4,6} and d≤r≤15−m at each group, and retain only assignments satisfying every pair test, Σ md≥the minimum surviving N for that s, and Σ mr≤186. Using only the minimum is valid because N enters as a capacity lower bound. The independent Python exact search returns no assignments for the ten possible s. The following arithmetic argument independently proves the contradiction using only the endpoint bounds. Thus the smaller side is at most five; the spectral row is still open.

There is also a short way to finish from the pair test without enumerating the partitions. Let `f(d)=1` for d=6 and 0 otherwise, and let z=r−d−f(d) at each group. The displayed pair test implies z+z'≥4: for each (d,d')∈{2,4,6}², check the finite cases of nonnegative excesses x=r−d, y=r'−d' with x+y<4+f(d)+f(d'). The centered distance numerator for opposite extreme profiles is
`6[(x+1)²+d−1+(y+1)²+d'−1−2(max(0,d+d'−6)+f(d')x+f(d)y)] − (d+x−d'−y)²`;
in all of these cases it is less than 144, as checked by Lean and Python.

Put B₀=Σmd and M₆=Σmf(d). Then B₀≥N and B₀≤4s+2M₆. If all z≥2, the profile mass is at least B₀+M₆+2s≥3N/2≥195, impossible. Otherwise exactly one group has z≤1 by the pair bound. Give it size m and value z; its value lies in {−1,0,1}, and all other groups have value at least 4−z. The total profile mass is then at least
`B₀+M₆+(4−z)s−(4−2z)m ≥ 3N/2+(2−z)(s−2m)`.
Since the mass is at most 186 and 3N/2≥195, we must have m>s/2. In particular m≥12, so d≤r≤15−m≤3 forces that group's degree capacity to be 2 per site. This gives N≤B₀≤6s−4m<4s≤124, contradicting N≥130. Lean checks these closing arithmetic implications, and the independent Python partition enumeration checks the result without using this argument.
