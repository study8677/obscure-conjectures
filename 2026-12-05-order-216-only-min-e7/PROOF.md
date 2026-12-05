# Restrictions on the five high components of the final order-216 candidate

The residual spectrum has 100 degree-16 highs and 116 degree-15
lows with positive Laplacian roots 2,12,18. All induced high
components are exceptional and their degrees are 10,12,14,16.
The [prior checkpoint](../2026-12-05-order-216-exceptional-bounds/PROOF.md)
rules out E6 and proves the bound on a component center's norm.
Use its Gram realization (18I-L=X^{\mathsf T}X), its common
center u of squared norm 12, and write z for the orthogonal
projection of u to any high component span. Put (q=\|z\|^2).
Since the rank is at most eight, the component has at most 36
vertices by the symmetric-tensor bound, so (0<q<17/2<12).

## Integrality excludes E8 for every center

In the Gram space (XX^{\mathsf T}) has eigenvalue 18 along u,
and eigenvalues at most 16 on its orthogonal complement.
Since (u\cdot z=q), this gives
$$
\sum_v (z\cdot X_v)^2 \le 16q+q^2/6 <18q
  =\sum_v z\cdot X_v .
$$
If z is in the component's root lattice, each product with every
vertex is an integer: all vertex projections are in its dual
because products with the generating high roots are integers.
Each such integer x satisfies (x^2\ge x), a contradiction.
The E8 Cartan determinant is one, so its dual equals its root
lattice. Thus no E8 component is possible, at any center norm.

## Exact E7 census

For the sum s of a component's high roots, (t=s/2) has products
6,7,8,9 with those roots and so belongs to their dual lattice.
Use the root coordinates from the E7 Cartan matrix and reflect
t to a dominant chamber. The checks enumerate every dominant
integer list of simple-root products for t whose squared norm
satisfies (6N\le 2\|t\|^2\le9N), (11\le N\le28).
The upper bound is the symmetric-tensor bound and the lower
bound follows from minimum degree ten. Positive inverse Cartan
entries make the coordinate bounds exhaustive. The search retains
quota vectors agreeing with the norm equation and with the
available roots; it also requires s to have integral simple-root
coordinates. In the same coordinate system, all dual z up
through squared norm 17/2 are enumerated by reflecting the
dominant representatives. For every pair t,z it checks
(z\cdot s=N), the bound (18q\le116+N), and selects compatible
roots from the slice (z\cdot v=1). High subsets are screened by
their exact root sum, degree and upper codegree bounds.
Quotas, coloring bounds, and coordinate intervals only prune
when completing the selection is impossible.

For each selected high, its mixed degree k and high-only triangle
count e impose a bound on c, the count of triangles using one
other high and one low. If (m=73-k/2-e), then (c+l=m)
with (0\le l\le\binom{k}{2}) and (c+2l\le7k); hence
(c\ge\max(m-\binom{k}{2},2m-7k)).
The low projection screen considers the entire short dual ball
(norm squared at most 3), retaining only 0/1 incidences and
each mixed edge's codegree cap. Distinct lows with identical
projection of norm squared a have residual norm squared 3−a
and mutual residual product at most 1−a; nonnegativity of the
norm square of their sum caps their number at
(floor(2/(a-1))). A projection touching an odd number
of highs in this component requires a nonzero projection in
another component (the low's total mixed degree is even).
All nonzero dual E7 vectors have squared norm at least 3/2;
therefore such a projection must have squared norm 3/2, the
profile table's multiplicity bound four. Taking the largest
possible contributions to c from k incident lows only
overestimates what is achievable. The resulting necessary types
are exactly the recorded sizes 18, 20, 22 and 24, all with
squared center norm 3/2. The census does not assert existence.

For size 24, move the center instead to a dominant chamber.
Only one norm-3/2 representative occurs and its 27-root slice
is degree sixteen. Delete three roots. The 45 retained masks
with even high degrees and the triangle screen have (s=16z).
Thus all highs have mixed degree 2 and 60 high-only triangles.
A touching low projection p with at most 15 incidences has
exactly 8: (s\cdot p=16(z\cdot p)), where z and p are dual
and the inverse Cartan denominator is 2. At any incident high
the low's contribution to c must be between 4 and 7. Indeed
the two contributions sum to at least (72-60-1=11), and
each is at most 7. The script counts only three such masks per
shape. A mask of size eight cannot repeat because two lows may
have at most six common neighbors. But the total of 48 mixed
incidences needs six distinct size-eight masks. This excludes 24.

Consequently every high component has size 18, 20 or 22 and squared
center norm 3/2. A total of 100 highs requires exactly five
components, with sizes (20^5), (18,20,20,20,22), or
(18,18,20,22,22). This does not exclude the final spectrum.
