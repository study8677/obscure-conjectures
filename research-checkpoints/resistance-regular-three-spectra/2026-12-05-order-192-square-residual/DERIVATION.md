## Premises and reduction

Consider a simple graph with degree classes 17 and 18 of sizes 68 and 124 and
Laplacian spectrum 0, 4, 12, 20 (0 simple and 4 of multiplicity five). Set
M=(L−12I)(L−20I)−J. It is positive semidefinite with nonzero eigenvalues 48
on the all-ones direction and 128 on the 4-eigenspace. Write M=VVᵀ, with row
vectors v in a six-dimensional Euclidean space. The low and high rows have
norm squares 1 and 5, respectively, by the degrees. The vector z=(Σv)/48
has squared norm 4 and v·z=1 for every row. Distinct low rows are orthogonal:
their integral inner product is −1, 0 or 1, and ±1 would imply equal or
opposite vectors; the latter violates v·z=1. At most four such rows exist by
Bessel's inequality. When there are three distinct low rows, augment them by
z minus their sum; with four, no augmentation is necessary. The four axes
are orthonormal, their sum is z, and each row has integer coordinates x on
them with sum 1. Residual coordinates y lie in a plane, with integral pairwise
dots and squared norms 0, 2 or 4, since ||x||² is odd. Low rows have y=0.
This plane is orthogonal to z, so Σy=0, Σyyᵀ=128I, and both coordinate
columns of the residual are in the 4-eigenspace of L.

## Exact planar classification

Choose independent anchors of norms squared a,b and dot c≥0 (replace the
second anchor by its negative for the calculation if necessary). For a row of
norm squared q, its anchor dots u,v obey
b u²−2cuv+a v²=q(ab−c²), u²≤aq and v²≤bq. Conversely those dots
determine a unique point in the plane of that norm. The integer lists are in
the certificate. Priority is both anchors of norm squared 2 when possible,
then exactly one, then two of norm squared 4.

* For (2,2,0), embed the anchors as √2 times the two unit axes. The list gives
  square coordinates √2(r,s), r,s∈{−1,0,1}. For (2,2,1) the list has
  only the two anchors and their difference up to sign, all of squared norm
  2. These three lines at 60° require equal populations by the off-diagonal
  and equal-diagonal tight-frame equations, but their total is 128.
* For (2,4,0), the list is exactly the orthogonal rectangle of two lengths √2
  and 2. For (2,4,1), all off-axis rows have q=4 and u=±1, so contribute
  7/2 each on the second perpendicular axis; this cannot sum to 128.
  For (2,4,2), embed the anchors as √2 times (1,0) and (1,1); the list is
  contained in the same square.
* When using only norm-four rows, (4,4,0) fits the square with anchors
  √2(1,1) and √2(1,−1). For c=1 or 3 the q=4 list consists only of the two
  anchor lines, nonorthogonal and hence unable to give scalar covariance.
  For c=2 there are three 60° lines, again needing equal counts but totaling
  64. Norm-two entries in these last four cases are inapplicable.

In the rectangle, variance and mean on the length-2 axis give 16 rows of
each sign. A vertex of one of these high-degree classes needs at least 14
same-sign neighbors, since its signed coordinate is an eigenvector of L at
4. Each size-16 class induces the complement of a matching, so any vertex
has at least C(14,2)−7=84 triangles. On the other hand the spectral identity
L³−36L²+368L−960I+5J=0 gives 2t=161−ℓ at every high vertex, where t is its
triangle count and ℓ its number of degree-17 neighbors. In fact
(L³)_{ii}=d_i³+2d_i²+Σ_{j~i}d_j−2t_i, and (L²)_{ii}=d_i²+d_i.
Thus t≤80 and ℓ is odd. This excludes the rectangle.

## Diagonal populations in the square

Variance and zero mean give 32 rows of each nonzero sign in either coordinate.
Cross covariance gives equal total populations on the two pairs of opposite
corners. A corner vertex needs neighbor sum 28 for the signed sum of its two
coordinates. A same-corner neighbor contributes 2; every other neighbor
contributes at most 1, with low rows contributing 0. Hence it needs at least
10+ℓ≥11 same-corner neighbors, and an occupied corner has at least 12 rows.
Moreover opposite corners cannot coexist. Corner residual norm squared is 4,
so x at either corner is a coordinate unit, and hence the dot between two
opposite corners is at most 1−4=−3. For nonadjacent distinct vertices
M_{ij} is their common-neighbor count minus 1, at least −1. Therefore every
opposite-corner pair would be adjacent. But the coordinate eigenvector gives
14 as the signed neighbor sum for either nonzero sign, so a vertex can have
at most two neighbors of the opposite sign (each reduces the maximum sum of
18 by two). Twelve opposite-corner neighbors are impossible.

If D counts corner rows, A axis rows and Z zero high rows, variance gives
A+2D=128, while A+D+Z=124, so D=Z+4>0. Cross covariance and the prohibition
on opposite corners now force exactly two adjacent corners in equal
populations. Their shared sign occurs just 32 times, so each population is
at most 16. In particular D≥24 and Z≥20. This is a necessary condition, not
a graph construction or a full exclusion.
