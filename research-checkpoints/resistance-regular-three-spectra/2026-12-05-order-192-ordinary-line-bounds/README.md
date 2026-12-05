# Order 192: all three remaining spectra obey ordinary-line and degree bounds

Each high-induced component must be an ordinary line graph, and each
high vertex has at least four neighbors of low degree. This applies to
both degree-21/22 candidates and to degree 29/30. It does not yet exclude
any whole spectrum. Run `python3 scripts/replay.py` to check the
[exact tables](certificates/bounds.json). The prerequisite
[exceptional-component exclusion](../2026-12-05-order-192-no-exceptional-components)
also supplies the spectra, degree parity and Gram matrix conventions.

## Common-neighbor bound in an ordinary base

A high vertex corresponds to a base edge uv, and the number l of
its low neighbors satisfies a+b=Z−l, where a,b are base degrees
and Z is the largest Laplacian eigenvalue (24 or 32). Two high
vertices sharing the star of a base endpoint of degree a are
adjacent and have at least a−2 common high neighbors. Their B
off-diagonal entry is their total common-neighbor count minus
6 for degree 22 and minus 8 for degree 30. The Gram norm bound
thus gives at most 16−a or 24−a common low neighbors,
respectively. In particular base degrees are at most 16 or 24.
For the vertex corresponding to uv, this bounds mixed triangles
by (a−1)min(l,C−a)+(b−1)min(l,C−b), where C=16 or C=24.
High-only triangles number C(a−1,2)+C(b−1,2)+g (here C(n,2)
is a binomial coefficient), where g is the number of common base
neighbors; g=0 in a bipartite base and g≤min(a,b)−1 always.
At most C(l,2) triangles have both other vertices low.

## Degree 29/30: exclude cocktail attachments

In a generalized-line representation a twin pair is e_u±e_f,
where f occurs in no other high row. Let T be the number of high
rows with coordinate 1 at its stem u. Each twin has high degree
T−2, so T=32−l≥14 because l≤18. Since w pairs to 1 with both
twins, its stem coordinate is 1/2. The coordinate sum of all
rows at the stem is therefore 32/2=16.

Each low row has stem coordinate 0, 1/2 or 1, the average of its
two 0/1 pairings. If those pairings differ, it has stem coordinate
1/2 and absolute f-coordinate 1/2; if they agree the f-coordinate
vanishes. The frame minimum 8 in direction e_f requires
2+q/4≥8, so at least q=24 low rows have differing pairings.
The total stem coordinate sum is then at least T+q/2≥26,
which contradicts 16. Hence all bases are ordinary. Applying
the preceding triangle upper bound to t=302−l/2, for even
0≤l≤18, leaves only l≥4 and base degrees at most 21.

## Degree 21/22: exclude l=2 after the earlier l=0 exclusion

For l=2 a+b=22 and t=137. In a bipartite base the triangle
upper-bound table just given (g=0) leaves only (a,b)=(14,8).
The base has at least 22 vertices. For a low projection, flip
the coordinate signs on one bipartition. Integer edge sums
become integer differences, so all coordinates have the same
fractional part. The projection lies in the span of the edge
rows; after the sign flip it is orthogonal to the all-ones
vector. Thus it is an integer assignment minus its mean.
Choose the integer assignment with modal value zero.

Its centered squared norm equals 1/n times the sum over all
unordered pairs of the squared integer differences, and is
at most 3. If no value occurs at more than n/2 positions,
at least n²/4 pairs disagree, contradicting n≥22. If k entries
differ from the mode, k(n−k)/n≤3; with k<n/2 and n≥22 this
forces k≤3. Cauchy–Schwarz bounds its centered squared norm
below by (1−k/n) times the uncentered squared norm. The
uncentered squared norm is therefore less than 4, and hence
at most 3 by integrality. Undo the sign flip: these uncentered
coordinates give the same edge sums and have at most three
nonzero entries. At endpoints with degrees ≥4 none can be
negative (all neighbors would need positive entries), and the
coordinates are 0 or 1. Each of the two low neighbors therefore
selects one endpoint, making at most 13+2 mixed triangles.
Together with C(13,2)+C(7,2) high-only and one low-low triangle
this is fewer than 137.

For a nonbipartite base of order at least 13 the previous
integer-projection argument bounds base degrees by 12.
At sum 22, the high-only triangle maximum is 100.
A low neighbor again selects one side and makes at most
11+2 mixed triangles, so even adding the low-low triangle
cannot reach 137. A base of order at most 12 can only have
sum 22 at order 12 and endpoint degrees 11,11. In that
case a strictly half-integral projection has entries ±1/2
and uses its entire norm budget 3, so its inner product
with w forces exactly eight positive entries (the base
coordinate of w is 1/2). If that low vertex sees the edge,
both endpoints are positive and its mixed contribution is
at most 2(8−2)=12. Integer projections also contribute at
most 10+2. The overall bound is 100+24+1<137.
