# Completeness of the rank-six finite exclusion

Assume a simple connected graph of order 198, degrees 15 and 16,
and Laplacian spectrum \(0^1, 3^6, 11^{54}, 18^{137}\).
There are 90 degree-15 and 108 degree-16 vertices by the trace.
Call these low and high. The spectral projector identity
\[
B=(L-11I)(L-18I)-J=120E_3
\]
gives vectors \(v_i\) in dimension six with Gram matrix \(B\).
Their squared norms are 2 and 5, their sum is zero, and
\(\sum_i v_i v_i^T=120I\). The parity, minimum of three
occurrences for each high vector, and the product floor -1 are
proved in the [structural reduction](../2026-12-05-order-198-rank-six-structure/PROOF.md).

## A basis covered by the finite generator

Select a six-element subset with probability proportional to its
basis Gram determinant (dependent subsets have probability zero).
By Cauchy–Binet the total weight is \(120^6\). More explicitly,
if \(M\) is the sum of \(v_i v_i^T\) over low vertices,
the polynomial \(\det(120I+(t-1)M)\) is the weight polynomial,
with exponent equal to the number of low vertices. Its logarithmic
derivative at one is \(\mathrm{tr}(M)/120=180/120\). By Markov's
inequality the total weight of subsets with at most one low vertex
is at least \(120^6/4\). Consequently a maximum-determinant
basis among those subsets has integer determinant at least
\[
\left\lceil\frac{120^6}{4(\binom{108}{6}+90\binom{108}{5})}\right\rceil=63.
\]
The upper bound \(5^6\) follows from Hadamard.

The lattice spanned over the integers by the frame vectors is
discrete: in coordinates of any six independent frame vectors,
every vector has coordinates in the dual Gram lattice, since its
six basis products are integers. Take an integral basis of the
generated lattice. Its Gram matrix \(H\) is integral, and the
frame coordinate matrix \(X\) is integral. The tight-frame
identity gives \(XX^T H=120I\). Thus \(\det H\) divides
\(120^6\). A frame basis determinant equals \(\det H\) times
a nonzero integer square, so prime exponents outside those of
120 are even. This justifies the generator's determinant filter.

The generator enumerates the Gram matrices in lexicographic canonical
order under all type-preserving permutations, with the single low
basis vector first when present. The first three products are in
nondecreasing order. They lie between -1 and 4 for an all-high
basis, or -1 and 3 with one low basis vector. These bounds and
the split by first product cover every canonical basis. The
selected maximum-determinant basis satisfies all generator filters.

## Every admissible frame vector is represented by a codeword

For a selected Gram matrix \(G\), record the six integral
basis products \(w\) of a frame vector \(v\). Its squared
norm is \(w^TG^{-1}w\). A basis vector itself is already
represented by a column of \(G\); a new vector of the same
norm as a basis vector cannot have their product equal to the
common squared norm, since this would make the vectors identical.
Cauchy–Schwarz on every independent basis prefix gives the
quadratic interval used by the generator for the next product.
On the full basis the norm constraint is an equality.
For a coordinate allowing replacement while keeping at most
one low basis vertex, the absolute coefficient of that coordinate
in \(G^{-1}w\) is at most one. Otherwise replacing the basis
vector multiplies the Gram determinant by the square of a coefficient
greater than one in magnitude, contradicting maximality.
All candidate products and coefficient bounds use integer
arithmetic via the adjugate and the positive determinant.

## Verification of the contradiction

If a type has population \(m\), the tight-frame identity
and zero sum give integer moment identities in the codeword
coordinates. The capped-projection test subtracts the required
basis copies before assigning the remaining population.
A candidate vector of squared norm \(q\) satisfies
\(\sum_i\langle v,v_i\rangle^2=120q\). After subtracting
the mandatory basis terms, each remaining copy of that profile
costs \(q^2\) from this budget. Thus the rounded-down capacity
used in the checker is an upper bound. For a direction in
codeword coordinates the scalar score \(x^2-sx\), or the
mean bound, is maximized by filling the best scores up to those
capacities separately for each degree type. A violated bound
is a contradiction verified for exactly that input basis.

For rows surviving that check, exact rational linear constraints
express the frame moments and, when used, necessary neighbor equations
for the basis vertices. The checker validates an integer Farkas
certificate: a signed combination of equations and a nonnegative
combination of upper bounds with each resulting variable coefficient
nonnegative and the resulting right-hand side negative.
The branch checker covers every integer population by the two
children of each split. If a profile is present, incompatible
profiles at product below -1 have zero copies and a high profile
has at least three copies. The branches may also use the frame
capacity \(m\le 120/q\) and integer floor splits. Every leaf
is a checked integer contradiction.

The [canonical positive replay](../2026-12-05-order-198-rank-six-canonical/),
[positive one-low tail](../2026-12-05-order-198-rank-six-one-tail/),
[all-high zero replay](../2026-12-05-order-198-rank-six-zero-high/),
[all-high negative replay](../2026-12-05-order-198-rank-six-negative-high/),
and this directory's one-low nonpositive replay exhaust all
(type, first-product) bands, with the positive products
grouped together. Therefore the assumed rank-six spectrum is
impossible. This is a finite exclusion, not a proof of the
unbounded-order existence or nonexistence question.
