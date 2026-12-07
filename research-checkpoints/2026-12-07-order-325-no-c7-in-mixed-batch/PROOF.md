# No seven-petal cocktail component in the surviving mixed star batch

Work in the order-325 degree 36/37 row, restricted to the
[mixed star and cocktail-party profiles](../2026-12-07-order-325-star-cocktail-farkas-certificates/PROOF.md)
surviving the prior checks. The
[shared-star theorem](../2026-12-07-order-325-seven-cocktail-star-mixtures/PROOF.md)
puts every half low on any C7 into at most ten labels on a
single star, with disjoint label sets for distinct sources.
At each C7 there are at least 28 distinct seven-bit words
of private signs. Their pair distances are 2, 4 or 6;
distance six requires a common label, while two words
of the same label have distance four or six.

## The forbidden neighborhood of a large label

Fix a source with h words and a label containing n of them.
Let e be the number of unordered distance-six pairs within
that label. Its signs are vectors in {−1,1}⁷, of squared
norm seven. Distinct signs at distance four contribute dot
−1, and those at distance six contribute −5. Their sum
therefore has squared norm

    7n − n(n−1) − 8e = 8n − n² − 8e ≥ 0.

Thus n≤8 and e≤floor((8n−n²)/8).

All words are in the same parity class of the seven-bit
cube, because all pair distances are even. This class has
64 words. Each word has exactly seven distance-six neighbors
in it, one per choice of the unique unchanged coordinate.
Any two words from our label have disjoint distance-six
neighborhoods: a common neighbor would make the two words
either equal or differ in exactly two coordinates, because
each differs from the neighbor in all but one coordinate.
This contradicts same-label distance four or six.

Consequently these neighborhoods contain 7n distinct
words, of which exactly 2e belong to the label. The other
7n−2e words cannot be used anywhere in the source, because
distance six requires the same label. Hence

    h ≤ 64 − 7n + 2e.

For n=6,7,8 the resulting caps on h are respectively 24, 15
and 8, each less than 28. Every label therefore contains at
most five words, and a C7 source requires at least six
labels. The same bound for n=5 gives h≤31, so a source with
32 words in fact needs at least eight labels. Also the
owner-axis identity from the previous proof makes h even:
its integral-mark count plus h/2 equals 25.

## Result for the batch

Two C7 sources would need at least twelve labels on the
common target star, because sources have disjoint label sets.
This exceeds the bound ten from the shared-star theorem.
The exact profile replay identifies seven profiles with
two C7s among the prior 53. These are excluded by the label-count argument alone, leaving 46 mixed
profiles at this step, including three with exactly one C7.
No conclusion is drawn here about other component families
or the entire 325 row.

## An owner-mark obstruction removes the single-source cases too

In fact, the preceding label-cap exclusion can be strengthened.
The shared-target result from the previous checkpoint applies to
all seventeen C7-containing profiles in the original mixed batch:
any used target has s=7 or s=9, and all C7 halves use that star.
Here we use the complete orthonormal label basis, including the
unused labels.

In the star component, if a low marks the subset K of the s high
vertices, its star projection y_K has
y_K·y_L=|K∩L|−|K||L|/(s+1). Let r be the residual of a
singleton-labelled C7 half. If only the full label is used, let
r be the negative of its residual instead. By the earlier
same-line argument, all singleton residuals are r and full
residuals are −r. We have
r²=1/(s+1), P_full·r=(s−1)/(2(s+1)), and r is perpendicular
to every high-component span. For every star singleton i form
e_i=y_{ {i} }+r and form e_F=y_{all}−r for the full label.
The same dot formula shows these s+1 vectors form an orthonormal
family even when some labels are unused. Each satisfies
P_full·e_l=1/2. They are perpendicular to the C7 owner axis.

Any low x that marks the C7 owner pairs with at least one half
low from that C7. Their dot is 1/2+x·e_l and must be a bit.
Write z=x·r−|K|/(s+1), where K is the star-neighbor subset
of x. Then x·e_i=z+1_{i∈K} and x·e_F=−z. Since at least
one such dot is ±1/2, all s+1 label coordinates of x are
half-integers. They consume squared norm at least (s+1)/4
in addition to one on the marked owner axis.

For s=9 this already exceeds three, so there can be no
marks. For s=7 it consumes the entire square norm three.
All eight label coordinates must be ±1/2 and x has no
component outside the label span and the C7 owner axis.
Unit common dot then requires their sum to be zero.
The option z=+1/2 forces all seven singleton coordinates
to be +1/2 and the full coordinate to be −1/2, so its sum
is three and is impossible. The only other value compatible
with the full coordinate is z=−1/2. The full coordinate is
then +1/2, and the singleton sum forces exactly three
marked star leaves. Each such low is determined by its
triple K of marked star leaves.

For two such lows with triples K and L, orthonormality gives
their full dot |K∩L| (the owner and full-label contributions
are included). As the dot must be 0 or 1, no pair of leaves
can belong to both triples. At most seven triples can be
used, since each uses three of the 21 leaf pairs. But every
C7 source needs at least nine integral owner marks, by the
prior cap of 32 halves. This contradiction finishes the
single-source cases and indeed excludes any C7 profile
to which the shared-target result applies.

Thus the seven two-source profiles and three single-source
profiles all drop out. Of the preceding 53 mixed profiles,
43 remain, none with C7.
