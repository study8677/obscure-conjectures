# C₅ half signs and star marks exclude one further profile

The profile is `1,20,20,22,22,22,23` (K₂,₈, two S₁₃, three C₅,
and C₆). The [exact frequency replay](../2026-12-07-order-325-integer-type-count-bounds/README.md)
requires at least 62 lows of type 20. Each such low carries one C₅
half and one leaf mark on an S₁₃. Write e for its exterior vector.
Its squared norm is 4/7, its exterior charge is 3/7, and the
exterior common direction has squared norm R=92/105.

The dot of two exterior vectors is at least 2(3/7)²/R−4/7=−7/46:
subtract the common projection and apply Cauchy to the remaining
vectors. If two such lows on the same source C₅ have identical
five private signs, their C₅ projection dot is 3/2 and their
star dot is at least −1/14. Their full dot would exceed 1, since
3/2−1/14−7/46>1. Thus each of the 32 words on each C₅ occurs at
most once across the two stars.

Group these lows by source C₅ and by parity of the private sign word.
Each class contains at most 16 lows. Between distinct classes the C₅
dot is an integer: it is zero for distinct components, and
(3−d)/2 for odd Hamming distance d on the same component.
The star dot is zero for distinct stars and an integer minus 1/14
inside a single star. Since the full low dot is a bit, the exterior
dot is congruent to zero or 1/14 modulo 1, respectively. Its absolute
value is at most 4/7, so the only actual exterior dots in those two
cases are zero and 1/14.

If four classes occur, choose one exterior vector per class.
Their sum has common charge 12/7 and squared norm at most
4(4/7)+12/14=22/7. Cauchy gives R≥(12/7)²/(22/7)=72/77>92/105.
Consequently at most three classes occur and the type has at most
48 lows, a contradiction. This excludes the profile, leaving 11 in
this particular mixture, not the whole spectral row.
