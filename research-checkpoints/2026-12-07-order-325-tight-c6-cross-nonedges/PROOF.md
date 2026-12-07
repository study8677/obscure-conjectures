# Two tight C₆ half sets have no cross edges

This is a necessary restriction on profile `4,20,22,22,23,23` only.
The [existing exact frequency bounds](../2026-12-07-order-325-integer-type-count-bounds/README.md)
force 56 to 57 lows of the pure C₆ half type (type 7) and exclude
all other C₆-half types in this profile. Each antipodal high pair
has equally many low neighbors, since both highs have the same
degree and the same degree inside the high graph. A C₆ owner marks
both endpoints, a half marks exactly one. Thus the half words
balance each petal sign, and the half count in each C₆ is even.
The petal frame inequality gives at least 28 per C₆. There are
two C₆s, so each has exactly 28 pure halves.

A unit petal contrast e has total squared frame projection
2+28/4=9. The ambient frame has no eigenvalue below 9 on the
span of the vectors, so e is a 9-eigenvector. Let ε_i be a
particular petal sign on a pure half. Taking the inner product
of F e=9e with a low v shows that the signed sum across its other
pure-half neighbors is 4 ε_v if v is a half in that source,
and zero otherwise. Indeed the highs contribute ε_v (zero
outside that source or for an owner); the low diagonal contributes
3ε_v/2 along a half; the total is 9ε_v/2. Multiplying the remainder
by two gives 4 ε_v. In particular a low in one source has even
degree to pure halves in the other source.

## If a cross edge exists, type 10 occurs at least 43 times

Select its two endpoints as anchors. Their squared exterior norms
are 5/4, their exterior charges are 1/2, and their exterior dot is
one. Enumerate for any other low its possible orientations relative
to each anchor: zero mark, integral owner, or C₆ half with one of
the seven Hamming distances. Each category records the high mark
count, high overlap, low bit and resulting exterior dot. Remove the
two-anchor projection using their 2-by-2 inverse Gram matrix,
and test Cauchy against the remaining common direction.

Each of the twelve highs in a C₆ has 27 low neighbors. After
subtracting the chosen anchor, an occupied component receives
318 total marks and 156 overlaps with its six selected highs.
Each anchor has 29 other low neighbors besides its chosen
cross-edge endpoint. Exterior sum and square rows follow from
the row-sum and frame bounds used in the
[prior anchored count test](../2026-12-07-order-325-one-heavy-star-occupancy/PROOF.md).
The extra signed rows above give sums 24 in the same source
(after multiplying against the six anchor signs) and −6 in the
other source (subtracting the anchor-edge contribution).
At least one other half neighbor in each direction is necessary
because cross degree is even.

The first exact dual rules out n₁₀≤42 in this anchored system.

## Two identical type-10 marks are impossible at that frequency

Type 10 has one mark at one of three sites in K₃,₉ and one at
one of 13 sites in S₁₃. At frequency at least 43, two lows must
have exactly the same marks, since there are only 39 choices.
They have high projected squared norm 155/84, exterior squared
norm 97/84, and exterior charge 5/28. Their exterior dot is
necessarily −71/84: full bit zero would violate Cauchy, so they
are adjacent. Their exterior sum u and difference w are
orthogonal, with squared norms 13/21 and 4, and charges 5/14 and 0.

For every other low enumerate its possible high overlaps with
the two fixed marks and its two adjacency bits. They determine
its exterior dots with u and w. Remove both projections and
check Cauchy on the rest. High overlap totals are 225 on the
nine marked K₃,₉ highs and 23 on the marked S₁₃ high after
subtracting the two chosen lows. The sum of the two bits over
all other lows is 50 and their difference sums to zero.

At least 28 other lows must distinguish the two chosen vertices:
the frame lower bound for w gives total squared Gram difference
at least 36. The two chosen rows contribute 8, the highs
contribute zero, and each other low contributes either zero
or one. The usual exterior sum and square rows for u give two
more necessary frame constraints. The second exact dual rules
out this duplicate-mark system at n₁₀≥43.

The two contradictions show there cannot be a cross edge at all
between the 28 pure halves of one C₆ and the 28 of the other C₆.
Their exterior spans are orthogonal. The whole profile is still
open, and the mixed-family count stays seven.
