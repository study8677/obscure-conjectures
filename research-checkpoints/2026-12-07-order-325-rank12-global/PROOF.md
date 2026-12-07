# Excluding an ordinary nonbipartite rank-12 component at order 325

**Scope.** The argument treats one type of high component in the 32/33 and
36/37 spectral rows of the [three-positive-root problem, §8](https://arxiv.org/abs/2611.21670).
It does not exclude either entire spectral row. It strengthens the
[32/33 cap of 36](https://github.com/study8677/obscure-conjectures/commit/c9c7e0a636198e3b8c918573b87b1530aa662d5d)
and gives a common proof with the already
[excluded 36/37 type](https://github.com/study8677/obscure-conjectures/commit/45dd088490b6b2dea407ad171c167a21f4212d66).

## Frame and coordinate model

Use the high norm-squared-two, low norm-squared-three frame from these
spectral rows. Distinct graph vectors have inner product zero or one, the
positive frame spectrum is bounded below by nine, and the graph-vector sum
is M P, where M is 35 for 32/33 and 39 for 36/37. A low vector pairs to one
with P. In the ordinary nonbipartite rank-12 component the high vectors
are eᵢ+eⱼ for the edges of a connected simple nonbipartite base on 12 sites,
and the other highs have zero projection onto these coordinates. These
are the frame hypotheses, not conclusions of the certificates.

Within the component every high pairs to one with P, so each base edge
imposes Pᵢ+Pⱼ=1. Propagate around an odd cycle and then along paths to
obtain Pᵢ=1/2 at every site. Each low vector y has yᵢ+yⱼ in {0,1}
on each base edge. Modulo the integers, neighboring coordinates are
negatives of one another. The odd cycle and connectivity imply that
the coordinates are all integral, or all strictly half-integral.

If there were no half-integral lows, the vector sum would be integral
at each site, whereas its required coordinate is M/2 for odd M.
A half-integral low uses all its squared norm three in the twelve
coordinates, so every coordinate is ±1/2 and its perpendicular part
is zero. Its inner product with P equals one, giving exactly four
negative sites, forming a set J. It is independent in the base, since
an edge with both endpoints negative would pair to −1. Two distinct
half-integral lows with negative sets J and K have inner product
|J∩K|−1: precisely 8−2|J∩K| signs differ. Thus |J∩K| is one or two.

## Lower bound on the number of half-integral lows

Fix one half-integral low with negative set J and fix i in J.
An integral low positive at i must have +1 there, since all integral
coordinates have magnitude at most one by the squared norm. Three
unit coordinates exhaust its norm and give a half-integer inner
product with P, so at most two are marked. A single mark at i gives
inner product −1/2 with the chosen half-integral low. If the second
mark is −1 outside J, the inner product is −1. If it is −1 at j
in J, use any base edge incident to j: such an edge exists by
connectivity, and its other endpoint cannot be i since J is
independent. That edge pairs to −1. A second positive at another
site of J also gives inner product −1. The only remaining form is
+1 at i and +1 at a site outside J, and that pair cannot be an edge
because it would pair to two.

Each such projection a=eᵢ+eⱼ occurs at most once among the lows. If two
lifts x and y had this projection, their perpendicular parts would
have norm one, and x·y in {0,1} would force those parts to be opposite
and x·y=1. For any other graph vector z, (x·z+y·z)/2=a·z is an
integer: z has integral or half-integral ordinary coordinates, and
a selects two of them. Therefore the two bits x·z and y·z coincide.
The full vertex Gram matrix would send the index difference of x and
y to twice itself (their diagonal entries are three and their mutual
inner product one). This is a positive eigenvalue below nine, which
is impossible.

All the dᵢ high edges at i go to the eight sites outside J. There are
at most 8−dᵢ integral lows positive at i, and other integral lows can
only lower the sum. The highs and integral lows consequently contribute
at most eight to coordinate i. Write H for the number of half-integral
lows and nᵢ for the number negative at site i. Their contribution is
H/2−nᵢ. Since the total is M/2, we have H−2nᵢ ≥ M−16 at each i in J.
Summing over J gives 4H−2Σnᵢ ≥ 4(M−16). The chosen four-set contributes
four to Σnᵢ and all other four-sets contribute at least one, so
Σnᵢ ≥ H+3. Together these imply H ≥ 2(M−16)+3, namely 41 or 49.

## Upper bound by a pair-space projection

In R⁶⁶ indexed by the unordered pairs of sites, let z_J mark the six
pairs contained in J. Let B be the site–pair incidence matrix, and
write U for the 12-by-12 all-ones matrix. Then BBᵀ=10I+U (diagonal 11,
off-diagonal 1), with inverse (I−U/22)/10 by U²=12U. Also
Bz_J=3·1_J. Projecting off the row space of B gives the projected
inner product for two sets intersecting in t sites:

    binom(t,2) − 9t/10 + 36/55.

Indeed, the term subtracted is (Bz_J)ᵀ(BBᵀ)⁻¹(Bz_K) and the
unprojected inner product is binom(t,2). Scaled by 110 this is
336 on the diagonal and −27 or −16 off diagonal. The squared norm
of the sum of the H projected vectors is nonnegative, so
0 ≤ 336H−16H(H−1). With H>0, this gives H≤22, contradicting both
coordinate-sum lower bounds.
