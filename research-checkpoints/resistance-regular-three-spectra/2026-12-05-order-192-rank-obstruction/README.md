# A rank obstruction excludes large nonbipartite bases

Both remaining degree-21/22 spectra at order 192 have no nonbipartite
base of order at least 13. The same conclusion holds for the degree-29/30
spectrum, independently of its complete Gram-basis exclusion. This does
not rule out small nonbipartite bases or bipartite bases in degree 21/22.
Run `python3 scripts/replay.py` for the exact
[rank-bound certificate](certificates/rank-bounds.json).

Let n be the order of a connected ordinary nonbipartite base,
Z the largest Laplacian root, and H=ZI−L the Gram matrix of rows h_i.
The high rows in this base are e_u+e_v, one for each base edge.
They span the whole base coordinate space, since a vector perpendicular
to every edge has opposite values across edges, and an odd cycle
forces them all to be zero. Rows from other high components are
orthogonal to this space.

Each low projection is integral when n≥13: integer edge sums and
an odd cycle give integral or strictly half-integral coordinates, and
the latter would exceed its squared norm budget 3. In degree 21/22
the [large-base bounds](../2026-12-05-order-192-large-line-base-bounds)
give base degrees at least four. In degree 29/30 the same checkpoint
gives base degree exactly seven. A negative integer coordinate at
a vertex of degree at least three needs a positive integer coordinate
at each of its neighbors, violating the norm budget. So low projections
are 0/1 with support at most three, and their selected vertices are
independent. At most two low rows select any particular pair of
positions: a two-position projection can repeat at most twice,
with antipodal unit residuals; if a third positive position is used,
the residual is zero, making any other such row impossible. A full
norm and a two-position projection cannot coexist on that pair
either, as their full dot would be at least two.

Write S=Σ h_i h_iᵀ for the frame operator, and w=(Σh_i)/Z.
Since (w,h_i)=1, its projection onto the base is all coordinates 1/2.
Each coordinate sum of the full row system is thus Z/2. In the base
projection all entries are 0/1, so every diagonal entry of S is
exactly Z/2. An off-diagonal entry is 1 at a base edge (no low row
can select both coordinates), and it is 0, 1, or 2 at a nonedge by
the two-position bound.

On the full row space the frame operator decomposes as
S=8I+βP+(Z−8)P₀, where P is the orthogonal projector for the
smallest positive Laplacian root, and P₀=wwᵀ/||w||² is the
constant-direction projector. Here β=12 for degree 21/22 and β=20
for degree 29/30. In the base coordinates the P₀ contribution has
all entries (Z−8)/(4||w||²), with ||w||²=192/Z.
Compress the projector P to the base and multiply by 24 or 20,
respectively, to obtain a positive semidefinite matrix M.
Its rank is at most the multiplicity of the smallest positive
Laplacian eigenvalue.

* **Degree 21/22:** constant contribution 1/2, hence M has diagonal
  7, off-diagonal entries −1, 1, or 3, and entry 1 at every base
  edge. With m base edges and m≥2n, this gives
  tr(M²)≤49n+9n(n−1)−16m≤n(9n+8). If rank≤5, Cauchy–Schwarz on
  eigenvalues demands 49n²≤5n(9n+8), impossible for n≥13.
* **Degree 29/30:** constant contribution 1, hence M has diagonal
  7 and all off-diagonal entries in {−1,0,1}. Rank≤4 would require
  49n²≤4n(n+48), again impossible for n≥13.
