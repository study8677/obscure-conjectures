# Excluding K5,9 together with three 13-edge stars

In the order-325 degree-36/37 row, suppose the high graph
has four components, from the complete bipartite base K5,9
and three ordinary star bases with 13 edges each. There are
45+3·13=84 highs. We use the
[degree and parity equations](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md),
the [frame identities](../2026-12-07-order-325-balanced-trace-budget/PROOF.md)
and the [K5,9 projection classification](../2026-12-07-order-325-mixed-bipartite-45-39-packing/PROOF.md).
In particular, the only projected bit patterns on K5,9
are zero or one/two marks on a single side of the base.
Three marks on the leaf side are excluded just as three
hub marks: squared norm 33/14 leaves a [short residual](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md) with no exterior high
neighbor, and they give an odd high-neighbor count.

For any one side with x marks in these complete
bipartite bases of total site count 14, the squared
projected norm is x−x²/14 and the common charge is the
high-neighbor count divided by 14. The high-neighbor
count equals x times the size of the other side.
The common squared costs are 45/14 for K5,9 and 13/14
for each star; the norm squared of the residual common
direction Q is 25/3−6=7/3. The rational script enumerates
projection counts with total squared norm at most three,
even total high-neighbor count and the residual common
Cauchy bound. Thirteen low types remain.

## A ten-mark low on a star is impossible

Call an A low one whose only nonzero component projection
marks ten sites of one 13-edge star. Its squared projected
norm is 20/7, residual squared norm 1/7, and residual
common charge 2/7. Its low degree is 36−10=26.

The exact pair check shows that the only possible adjacent
low types to A are A; B, who marks two sites of one star
and nothing else; D, who marks one full star and a singleton
of another; and E, who marks one full star and one leaf
on the size-nine side of K5,9. The script tests every
alignment of star slots. For markings of sizes k,l on the
same side of a root base the projected dot is j−kl/14
with j their overlap; for opposite sides it is kl/14.
Add over the four components, and apply Cauchy–Schwarz after
subtracting the projection of the residuals onto Q. A pair
can be adjacent only if the resulting dot interval contains
one. This is only a necessary test and suffices for the list.

Two A lows on different stars cannot be adjacent because
their projected dot is zero. On the same star, let r denote
the intersection size of their complementary triples; their
projected dot is r−1/7, and their residual dot has magnitude
at most 1/7. A bit full dot forces it to equal r, their
residuals to be identical, and their complementary triples
to meet in at most one point. Thus the triples are distinct,
and each site appears in at most six, as each occurrence
uses two new sites among the other twelve. An A low has at
most 15 A neighbors, since each must share one of the three
sites of its complement and there are at most five others
through each site. All A lows on a fixed occupied star
have the same residual vector u, of squared norm 1/7.

An adjacent B must mark the same star; otherwise its
projected dot with A is zero and the residual product is at
most 3/7. On the same star, the projected dot is at most
4/7 and equality requires that A marks both B sites. The
residual Cauchy bound must then be attained at 3/7, so B has
residual exactly 3u. Consequently, any two such B neighbors
of A lows on that star have full dot equal to their marked
pair intersection plus one. To be bits the pairs must be
disjoint, allowing at most six B neighbors.

Any adjacent D or E must mark all thirteen sites on A's
star. If D has only its singleton there the component dot
is at most 2/7; if neither mark is there it is zero, and
the same zero applies to an E with a different full star.
The residual absolute bound is sqrt(8)/7<3/7. For a D or E
with full star there, the component dot is 5/7 and adjacency
forces residual dot 2/7 with u. Its residual therefore
has the form 2u+v with v perpendicular to u and squared
norm 4/7. Remove the u direction from Q; the remaining
common norm squared is 7/3−4/7=37/21. The pairing of v
with that direction is −4/7 for D and −6/7 for E, since the
original residual charges are zero and −2/7 respectively.

For two connectors of the same kind on this star, residual
dot is at least twice the square of that remaining charge
divided by 37/21. This follows by removing the remaining
common direction from both v vectors and using Cauchy;
their common 2u term cancels the −4/7 in the lower estimate.
The rest of their component dot is at least 6/7: the
identical full star gives 13/14 and the remaining singles
can contribute no less than −1/14. For either remaining
charge the combined lower bound exceeds one. Hence there
is at most one D and at most one E serving an occupied
A star. Every A has at most 15+6+1+1=23 low neighbors,
contradicting 26.

## Adding the remaining exact inequalities

Let s₀ and s₁ be the low charges on K5,9 and on all three
stars. Let e₀ be the squared projection on the zero-sum
nine-site sector of K5,9, and e₁ the sum of the three
zero-sum leaf-sector norms for the stars. On one side of
size b the zero-sum norm of k marks is k−k²/b. The exact
thirteen-type list gives, for every type other than A,

    (14/9)s₀ + (14/13)s₁ + e₀/2 + e₁ ≤ 2.

All actual lows satisfy this inequality, since A was just
excluded. Their charge totals are 39·(45/14)−45 and
39·(39/14)−39, by the graph-vector sum. The sector trace
lower bounds after subtracting the highs are
(9−5)·8=32 for e₀ and 3·(9−1)·12=288 for e₁.
Summing the inequality over 241 lows contradicts these
requirements by a margin of 22. The contradiction is
for this one overlay only.
