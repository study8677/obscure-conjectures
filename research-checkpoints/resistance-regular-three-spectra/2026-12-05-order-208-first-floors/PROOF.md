# Mixed-neighbor floors for the two order-208 spectra

The [arithmetic roster](../2026-12-05-orders-204-209-arithmetic/)
leaves degrees 23/24 with roots 2,20,26, and degrees 29/30 with
roots 2,26,32. Let a=2<b<c denote the positive Laplacian eigenvalues,
let n=208 and put B=(L−bI)(L−cI)−(bc/n)J. This is a positive
multiple of the projector onto the a-eigenspace. Its diagonal
in degree d is d²+d−(b+c)d+bc−bc/n. For adjacent vertices of
degrees x,y the off-diagonal is the codegree minus x+y−b−c+bc/n;
for nonadjacent vertices it is the codegree minus bc/n.
Cauchy therefore bounds high-edge/high-nonedge/mixed-edge codegrees
by (18,16,15) or (24,22,21). In degrees 29/30 the low-pair bound
is 20 for both edge choices. The identity LB=2B gives a total
deficit 2B_ii in the row of a high vertex, where the cost of an
edge is B_ii−B_ij. All costs are nonnegative and a mixed edge
costs at least two.

For a high of degree D with k low neighbors, the diagonal of
the cubic spectral identity gives 2T+k=405 or 684 for its
triangle count T. Thus k is odd and at most 13 in the first
spectrum, or even and at most 18 in the second. Its high
neighborhood size is m=D−k. If that neighborhood has e edges,
then e≥T−Ck where C is the mixed-edge codegree cap: every
mixed triangle is counted at least once by summing over its k
marked mixed edges.

## Exceptional components

Use the least-eigenvalue-minus-two classification, as in the
[order-204 checkpoint](../2026-12-05-order-204-rank-six-k10-exceptional-and-cocktail/PROOF.md).
Since c=D+2, the high block of G=cI−L is 2I+A_H. In an
exceptional component embed the high norm-two vectors into
E8. Fix the marked root u. The 56 roots v with u·v=1
are paired by v↦u−v, whose members have mutual product −1.
At most one per pair can be selected. Subtract u/2 from each
neighbor direction. The two choices in each pair are then
opposite; the sum of their outer products, taking one per pair,
is (6I) on the seven-dimensional perpendicular space.
The script checks this exactly for every marked root using
integer coordinates.

For the m selected roots the associated projected column matrix
W satisfies WWᵀ≤6I. It follows that
(|sum (v-u/2)|^2le6m). Since
(|sum v|^2=2m+2e=m^2/2+|sum(v-u/2)|^2),
we have m≤28 and e≤floor(m²/4)+2m. This excludes k=1,3
in the first spectrum and k=0,2,4,6,8 in the second.

## Generalized-line components

An attachment at weight w has high degree w−2. Its opposite
attachment has at least w−2 common high neighbors, so a mark
of this kind requires m≤the high-nonedge cap. This excludes
attachments for each k=1,3 or k=0,2,4 in the respective spectra.

An ordinary marked edge has endpoint weights a₀≤b₀ with
a₀+b₀=m+2. A host with attachments has weight at most the
high-nonedge cap plus two. A host without attachments and
weight at least two contains two ordinary incidences with
at least weight minus two common highs; hence b₀ cannot
exceed the high-edge cap plus two. At an ordinary mark the
high triangle count is at most
(inom{a_0-1}{2}+inom{b_0-1}{2}-A+r), where A counts
opposite attachment pairs at the larger endpoint, and r
counts shared base neighbors. Dropping attachment deletions
at the smaller endpoint can only increase the bound.
All ordinary base edges have odd endpoint-weight sum in the
first spectrum, so the base is bipartite and r=0. In the
second spectrum weight sums are at least 14. A shared base
neighbor would have weight at most a₀ from the upper bound
on its sum with b₀, and at least 14−a₀ from the lower bound,
so r=0 when 2a₀<14. Otherwise r≤a₀−1 suffices. The script
enumerates the remaining ordinary shapes at the five
targeted k values; no listed shape has attachments.

In a pure star of weight b₀ the high Gram matrix equals I+J.
A marked low touching r₀ star vertices has projected squared
norm (r_0-r_0^2/(b_0+1)le3), and r₀≤C+1 by the
mixed-edge codegree cap. In every remaining shape except
(4,24), this forces r₀≤3. Thus each low meets at most
(2+(a_0-1)) high neighbors of the mark. Counting all
(inom{k}{2}) potential low edges as well still gives
fewer than T−e additional triangles.

For the (4,24) shape with k=4, e=256 and T=340, the
additional 84 triangles exhaust the mixed-edge cap (4C=84).
Consequently the four marked lows have no low-low edges
and each meets exactly 21 high neighbors of the mark. The
only possible star count is r₀=22; all 21 of its high
neighbors of the mark lie in that star. Two such low masks
on 23 neighbors share at least 19 highs and, with the mark,
share at least 20 in the star. The low-pair cap is 20, hence
this is exactly their overlap. Their big-star projections
then have dot product (20-22^2/25=16/25). Both residual
squared norms are (3-(22-22^2/25)=9/25), so the residuals
cannot cancel the dot product to produce a nonedge. This
contradiction closes the remaining k=4 shape.

It follows that k≥5 for degrees 23/24 and k≥6 for degrees
29/30. These are partial exclusions, not impossibility of
either spectrum.
