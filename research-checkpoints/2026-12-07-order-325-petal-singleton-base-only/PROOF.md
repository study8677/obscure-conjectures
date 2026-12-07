# The order-325 petal components have a single-site base

We strengthen the [rank-nine cap](../2026-12-07-order-325-petal-rank-nine-cap/PROOF.md)
for both order-325 rows. Use the [order-325 parity and high-degree bounds](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md).
All highs have even induced high degree and degree at least six.
The minimum positive frame eigenvalue is nine, and lows have squared
norm three. As in the previous cap, the petal twin difference
gives at least 28 half-integral projected lows.

## No rank-nine petal component

At rank nine each half-integral projection has nine coordinates
±1/2, leaving squared residual norm 3/4. The fixed owner of
a chosen petal has sign + for every one of these lows. Delete
its sign to obtain an eight-coordinate sign pattern. If two
patterns are at Hamming distance d, and the full dot of the
lows is g (a bit off the diagonal), their normalized residual
unit vectors have dot s=(4g−9+2d)/3. By |s|≤1 the only
off-diagonal triples (d,g,3s) are the eight listed in the
exact checker.

Write K_j(d)=Σ_i (−1)^i binom(d,i)binom(8−d,j−i). The scalar
character-square sum gives Σ_{x,y} K_j(d(x,y))≥0, as in the
earlier code bound. Writing u_x for the unit residual vector
of low x, we also have Σ_{x,y}(u_x·u_y)K_j(d(x,y))≥0:
for each j-subset of sign coordinates, sum the squared norm
of the sum of the signed u_x, then sum over subsets. This
is the vector-character argument used in the
[earlier order-324 bound](https://github.com/study8677/obscure-conjectures/commit/eba43a4ae9cc5315f27f06c1a0ab5e40bad68b54).

A nonnegative linear combination of these sums uses the kernel

    4 K₂ + K₃ + K₈ + s(12 K₁ + 3 K₂ + 3 K₇ + 12 K₈).

Three times this kernel is 1155 on the diagonal and −45 on
each of the eight allowed off-diagonal triples. Python checks
the coefficients both by the binomial formula and by direct
character enumeration. For h half-integral lows the kernel
sum is therefore 1155h−45h(h−1), which is negative for h≥28.
Thus rank nine is impossible, and every remaining petal
component has rank at most eight.

## No ordinary edge can occur in the base

Assume a connected base with an ordinary edge. The common
projection has owner coordinate one, opposite-side coordinate
zero, and zero private coordinates. This follows from the
two roots at each owner and propagates along ordinary edges;
an odd cycle would be inconsistent. All owners are on one side.
Write a and b for the side sizes (a is the owner side) and
k for the number of private axes, so a+b+k≤8 and k≥1.

All base degrees are even: at a petal its high degree is the
owner's degree plus twice its petal count minus two; along
an ordinary base edge the parity of the high degree forces
the two base degrees to have the same parity. Connectivity
then gives even degrees everywhere, so both side sizes are
at least two. If an owner-side site carries no petal, one
of its ordinary edges gives a high of degree at most
a+b−2≤5 (the opposite side carries no petals either).
Thus all a sites own petals, and k≥a. An owner i with
base degree d_i and k_i petals must satisfy d_i+2k_i≥8.
Summing gives 8a≤2a floor(b/2)+2k. This is impossible under
a,b≥2, k≥a and a+b+k≤8, as verified on all seven triples.

## Singleton boundary

If the connected base has no ordinary edge it consists of
a single site. The high component is the cocktail-party
graph (the complete graph with one disjoint matching removed)
on 2k vertices, rank k+1, with induced degree 2k−2.
Thus 4≤k≤7. These sizes are not ruled out by this checkpoint
and must remain in a general packing inventory. Their
projection cost is one. The [petal-rich trace bound](../2026-12-07-order-325-petal-rich-trace/PROOF.md)
with a=1 and b=0 gives fractional middle trace at least
27/35 or 97/125 in the two rows. No full spectral row
is excluded by this checkpoint.
