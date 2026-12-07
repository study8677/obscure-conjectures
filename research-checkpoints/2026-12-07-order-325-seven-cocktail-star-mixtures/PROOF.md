# A shared target star can support at most two seven-petal sources

We work in the order-325 degree-36/37 row and in the
[previous star/cocktail-party batch](../2026-12-07-order-325-star-cocktail-farkas-certificates/PROOF.md).
Write C7 for a seven-petal cocktail-party component. Out of
the 60 remaining mixed profiles, 17 contain C7. We show
seven of these, namely the profiles with three or five C7s,
are impossible.

## All C7 halves target one star

Use the [projection and half-count rules](../2026-12-07-order-325-petal-rich-trace/PROOF.md)
for each individual cocktail component. Each C7 has at
least 28 half lows. A C7 half projection has squared norm
2, common dot 1/2, and pairs to a one with seven highs.
The total number of high neighbors of a low is even.
Outside its source, every nonzero projection costs at least
7/8, so there is exactly one outside component on which
this low projects nontrivially. An integral cocktail mark
has an even high count, and another half projection costs
at least 5/4. The outside component must be a star.

A star of size s has squared projection norm k−k²/(s+1)
for a low marking k highs. The positive k with this norm
at most one are 1 and s, giving s singleton labels and
one full label. Let delta=1/(s+1). The squared norm of
the residual off all component spans is delta. Its dot
with the outside common vector is (s−1)/(2(s+1)) for a
singleton label and the negative of that for a full label.

For two C7 halves using the same target, their C7
contribution is zero for different sources; for a common
source it is 2−d/2, where d is the distance between the
seven private signs. The star contribution is 1−delta
for identical labels, −delta for distinct singletons and
+delta for a singleton/full pair. In each case the sum of
the star and residual contributions differs from an integer
by at most 2 delta, less than 1/2. Since the full dot must
be a bit, the C7 contribution is an integer. The residual
dot must therefore be +delta when the labels are of the
same kind and −delta otherwise. Equality in the residual
Cauchy–Schwarz bound puts them on a single line; opposite
kinds give opposite signs. If two target stars differ,
the only potential component dot is a multiple of 1/2 on
their C7 source. Their residual dot, of magnitude at most
1/8, must then be zero. Thus used stars require mutually
orthogonal residual lines.

Each used star costs at least (s−1)²/(4(s+1)) of the
squared common-vector budget on its line. The exact
replay checks all seventeen profiles against their unused
budget R. In none can any two star lines coexist. A
single used star must have s≤9, so the shared target has
at most ten labels.

## A source uses at least four labels and needs nine marks

For each target label add its signed residual vector to
its star projection. Call the resulting fixed vector e_l.
The dot relations above show that the used e_l are
orthonormal. They are perpendicular to the C7 spans and
each pairs to 1/2 with the full common vector. Thus a
C7 half low is its C7 projection plus its e_l.

Within one source, distinct lows cannot have both the same
word and the same label: that would make their full vectors
identical of squared norm three, contrary to a bit dot.
A repeated word with different labels would have full dot 2,
also impossible. If two words have the same label their
distance is 4 or 6, so their sign vectors in length seven
have dot at most −1. For a label containing n words the
squared norm of their sign sum is at most 7n−n(n−1), hence
n≤8. At least 28 halves therefore need at least four labels.

Let h be the number of words at a source. Their distinct
distances are 2, 4 or 6; distance six requires the same
label. The distance-six graph has degree at most one.
Indeed two distinct six-flips from the same word have
distance two from each other; they would share its label,
which forbids distance two. Thus the ordered distance-six
count N6 is at most h.

For signed bit words, the Krawtchouk kernel K_j(d) is the
sum of their coordinate characters over the j-subsets of
the seven coordinates. Summing this kernel over ordered
pairs gives a sum of squares, so the same is true of
2K_2+K_3. At distances 0,2,4,6 this combination is
77,−3,−3,13, respectively. Consequently
0≤77h−3h(h−1)+16N6≤93h−3h(h−1), giving h≤32.
The projection of the graph-vector sum onto each C7 owner
axis requires its integral-mark count to be 39−14−h/2≥9.
No C7 half low can supply such an integral mark elsewhere,
because its source plus its star already consume squared
norm at least 2+7/8.

## Label sets of distinct sources are disjoint

Connect sources whose used label sets intersect. For an
integral-on-all-C7 low vector x, its dot with a half on
source i carrying label l is x·e_l plus 1/2 if x marks i,
and x·e_l otherwise. Both dots must be bits on a shared
label, so it marks both of those sources or neither. Thus
its marks are constant on each connected group of sources.

Marking a group with more than three sources exceeds squared
norm three. Marking a group of three uses all the norm on
owner axes and would give common dot three instead of one.
Marking a group of exactly two uses squared norm two on
owner axes, and the bit condition forces value ±1/2 in
each used label direction. There are at least four such
orthonormal directions, so the norm bound forces exactly
four and no other contribution. Since each e_l pairs to
1/2 with the common vector, dot one requires all four
coordinates to be −1/2. Hence there is at most one vector
marking this group, since two copies give full dot three.
This is incompatible with the requisite nine marks for
each source. There can be no nontrivial group. Disjoint
sets of at least four labels fit at most two sources into
ten labels.

The seven profiles containing three or five C7s are
therefore excluded, leaving 53 of the previous 60 mixed
profiles. No other component classes or full spectra are
resolved by this argument.
