# Two occupied stars force a C₅ sign conflict

Consider profile `0,20,20,22,23,23,23): K₂,₆, two S₁₃,
one C₅, and three C₆. The
[exact frequency certificates](../2026-12-07-order-325-integer-type-count-bounds/README.md)
require at least 20 owner lows (type 29) and at least 16 positive
half lows (type 19). A type-29 low owns one C₆ and marks two
sites on one S₁₃. Its exterior vector has squared norm 2/7 and
common charge −1/7.

For two type-29 lows on the same star, the high dot is an integer
minus 2/7. The full dot is a bit and the absolute exterior dot
is at most 2/7. Hence the exterior dot is exactly 2/7, so the
two exterior vectors coincide. If they also use the same C₆,
their high dot is 1+overlap−2/7, making the full dot 1+overlap.
Their two-site markings must therefore be disjoint, allowing
at most six lows per C₆-star pair. Each star can host at most
18 owner lows. Since at least 20 occur, both stars occur.
Across different stars the high dot of two such lows is integral,
so their exterior dot is zero. Denote the two resulting orthogonal
exterior vectors by r₁,r₂.

The common exterior squared norm is 41/42. Remove its projections
onto r₁,r₂; the remaining squared norm is
41/42−2(1/7)²/(2/7)=5/6. The only possible C₅-half types are 19
(singleton S₁₃ mark) and 20 (full S₁₃ mark). Their charges are
+3/7 and −3/7, with exterior squared norm 4/7. Their exterior dot
with the owner vector of their star is forced to be +1/7 and
−1/7 respectively, by the high dot and Cauchy. Their dot with
the other owner vector is zero. After removing the projections
onto r₁,r₂, both types have squared norm 1/2, with charges +1/2
and −1/2 respectively.

For two positive half lows, the owner-direction contribution
cancels the star dot's fractional part, leaving at most an
additional 1 if they mark the same leaf on the same star.
For mixed positive and negative half lows, the star and
owner-direction terms cancel entirely. The C₅ projection dot
is (3−j)/2 where j is Hamming distance of their private signs.
The remaining exterior dot is therefore zero for opposite word
parities, or ±1/2 for the same parity.
An orthogonal pair with squared norms 1/2 and charges ±1/2
would require common squared norm at least 1, exceeding 5/6.
Thus all positive type-19 words have the same parity and
the same remaining exterior vector: a negative dot −1/2 would
give opposite vectors with equal nonzero charge. Identical words
would make their full dot at least 2, so the required 16 positive
lows exhaust that parity class.

A negative type-20 word would have the same parity by the
orthogonal-pair argument. Its matching positive word
(Hamming distance 0) forces remaining exterior dot −1/2.
All positive vertices have the same remaining exterior vector,
so the dot to the positive word at Hamming distance 4 is also
−1/2. The full dot of that pair would be −1, impossible.
Consequently no negative halves occur. But the C₅ petal contrast
frame needs at least 28 half vertices: on a unit contrast direction
the highs contribute 2, each half contributes 1/4, and the smallest
frame eigenvalue is 9. The 16 positive halves cannot supply this.

This excludes the entire profile and leaves eight profiles in this
mixed family. The full degree-36/37 row remains open.
