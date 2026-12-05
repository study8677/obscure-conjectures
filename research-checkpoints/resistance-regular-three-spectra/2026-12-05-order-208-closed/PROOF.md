# Generalized-line component restriction

The remaining order-208 spectrum has degrees 23/24. The
[preceding checkpoint](../2026-12-05-order-208-rank-six-k9-closed/PROOF.md)
forces each high to have k∈{11,13} low neighbors, hence only
13 or 11 high neighbors. The high-edge codegree cap is 18,
the mixed-edge cap is 15, and the total high projector
deficit is 27 with at least 2 spent on each mixed edge.

An ordinary base edge has endpoint weights a≤b with sum
24−k+2. Each of the a−1 high neighbors on the smaller side
has at most a−2 neighbors among the marked high neighbors:
the base is bipartite by endpoint parity, and any opposite
pairs at this side only delete edges. Its deficit on its
edge to the mark is therefore at least
max(0,18−k−(a−2)), using at most k common lows there.
Summing over the a−1 such highs gives an upper bound of
27−2k on this product. The integer check shows that for
k=11 the only weights are (1,14), and for k=13 only (1,12).
Thus every ordinary edge connects a weight-one vertex to an
even host of weight twelve or fourteen. An attachment would
require an odd host, since its high degree is host weight
minus two. It cannot coexist with an ordinary edge at that
host by the established weight list. Nor can the host have
only attachments, since then its weight is even. It follows
that generalized-line components are K12 or K14.

Suppose a generalized-line K14 occurs. At each high mark,
k=11, the high-neighborhood contributes 78 triangles, and
T=197, leaving 119 mixed triangles. The mark and each of the
13 other highs share twelve highs, hence share at most six lows.
Consequently the total c of the eleven marked low masks is at
most 78. The pure star projection bound on a low's r touched
highs is (r-r^2/15le3). This forces r≤4 or r≥11. Call
the latter lows large. Each large low contributes at least
ten to c, so their count t is at most seven. The combination
of the mixed cap for large lows and at most three high
neighbors for each small low bounds the mixed triangle count
by (15t+3(11-t)+inom{11-t}{2}). It is below 119 if t≤6,
so there are seven large and four small lows.

The induced low degrees of the large ones are at most five.
It follows that the number l of induced low edges is at most
(7cdot5+inom42=41). Since c+l=119 and c≤78, both bounds
are tight. In particular large lows have no edges to one
another, and every large low has exactly ten high neighbors
in the marked neighborhood (eleven in the full K14).
Two such low projections onto the K14 span have mutual
product (s-121/15), where s is the overlap of their
eleven-high masks. Each residual squared norm is (1/15).
As they are nonadjacent, their total product is zero; this
is possible only when s=8. Thus the missing three-high
sets of the seven large lows are disjoint, which would
require 21 high vertices in a fourteen-vertex clique.
This is a contradiction. Only K12 is possible among
generalized-line components.

## Exhaustion of the exceptional high components

Suppose an exceptional component has high norm-two Gram
vectors v_i in type E6, E7 or E8. These are distinct roots
in the corresponding lattice, and every distinct pair has
product 0 or 1. Let (s=sum_i v_i). A vertex has high
degree either 11 or 13, so (v_icdot s=13) or 15. If x
roots have the first product and y the second, then
(|s|^2=13x+15y). There are at least twelve vertices and
at most 100, so (156le|s|^2le1500). This is an even
integer since s is in an even root lattice.

Apply Weyl symmetry to move s to the dominant chamber. Its
simple-root products k_i are nonnegative integers. The
generator computes the exact Cartan inverse H and root list
by reflection, using the rank-6, rank-7 and rank-8 Cartan
diagrams. The squared norm is (k^mathsf{T}Hk). All entries
of H are positive; thus as the recursion appends a
nonnegative coordinate, the current partial squared norm
only increases. This exhausts the even norms in the stated
range, and the reported counts include all such dual
directions before filtering.

At a given direction count how many roots have product 13 or
15 with s. These upper-bound x and y. Requiring the norm
identity and the total component-size interval leaves exactly
19 directions and 20 choices of (x,y). For each choice except
the special case below, use the compatibility graph of roots
with eligible products. Distinct eligible roots are compatible
precisely when their product is nonnegative, since unequal
roots of squared norm 2 can only have product at most 1.
A candidate component is a clique of size x+y with the prescribed
counts, whose exact coordinate sum is (s=Hk). Nonintegral
coordinates of s cannot be a sum of roots and are rejected.
The search recursively uses both degree-type quotas, a
greedy coloring into independent sets as an upper bound on
remaining clique size, and the exact sum test at the leaves.
Coloring is used for a necessary bound, not for approximate
clique selection. All 19 choices handled by this search return
zero witnesses.

The special choice has type E8, x=26, y=0, and (s=13t)
for a verified norm-two root t. The 56 eligible high roots
with (vcdot t=1) are paired by (vmapsto t-v); a pair
has product −1, so at most one can be selected. After 26
selections there are only two unused pairs. A low meeting the
component has projection p of squared norm at most three in
the self-dual even E8 lattice, so p must be a root of squared
norm two. Its number of neighbors in the component is
(pcdot s=13(pcdot t)). This is positive and at most its
degree 23, so (pcdot t=1). Such p must come from an unused
pair: a selected p has product 2 with itself, and a selected
t−p has product −1 with p, both impossible high-low products.
There are at most four possible low projections. A fixed
projection of squared norm two occurs at most twice, since
two distinct lows with that projection have unit residuals
and require residual mutual product −1 (a total product of zero in
the full graph is impossible). Three pairwise antipodal
unit residuals do not exist. Thus at most eight lows meet
the component, but each of its 26 highs has high degree
eleven and needs thirteen low neighbors. This excludes the
last exceptional candidate.

## Order 208

Every high component would now be K12. The necessary spectrum
roster counts exactly 100 highs; this is not divisible by 12.
The last degree-23/24 spectrum is excluded. The
[degree-29/30 spectrum](../2026-12-05-order-208-rank-five-closed/)
was already excluded. The
[arithmetic roster](../2026-12-05-orders-204-209-arithmetic/)
also has no spectrum at order 209. With all smaller orders
already checked, the consecutive lower bound is 210.
