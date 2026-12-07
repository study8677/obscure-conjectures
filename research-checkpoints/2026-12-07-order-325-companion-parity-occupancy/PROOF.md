# Companion classes cannot fill the two C₅ components

Consider profile `4,19,20,20,22,22`. The 
[heavy-star checkpoint](../2026-12-07-order-325-one-heavy-star-occupancy/PROOF.md)
fixes one occupied S₁₃, excludes double C₅ halfs via the earlier
frequency bounds, and requires the two additional types 13 and 32.
All C₅ halves avoid the occupied S₁₃. Remove its exterior direction;
the common squared norm becomes R'=31/42.

There are three possible kinds of companion mark for a C₅ half:
K₃,₉ singleton, S₁₁ singleton/full, or S₁₃ singleton/full on the
unoccupied S₁₃. For each kind orient the exterior by the sign of its
common charge. This gives squared norms (7/12, 7/12, 4/7)
and positive charges (1/4, 5/12, 3/7), respectively.

## Finite companion and parity model

For each source C₅ and each parity of its five-sign word, and for each
companion kind, there is one exterior direction if that category
occurs. To see this, half-projection dots are half-integers at even
distance and integers at odd distance. For the same companion,
the high companion dot is an integer minus 1/v if the charge signs
match and an integer plus 1/v otherwise, with v=12 for K₃,₉ and
S₁₁ and v=14 for S₁₃. The oriented exterior dot therefore equals
1/v across different source-parity classes. Within one class its
value is either the squared norm d=1/2+1/v or d−1. The negative
value is excluded by common-projection Cauchy, using R'=31/42
(the weakest case is K₃,₉ with charge 1/4). Equality at d means
identical oriented vectors. For different companions the exterior
dot is zero across classes and +1/2 within the same class. The
alternative −1/2 in the latter case would make their sum have
too small a squared norm to support both positive charges.

Within a class the K₃,₉ large side supplies at most 16 words:
identical words on the same side are impossible. Each of the
three small-side sites supplies at most two words, since those words
must have pairwise Hamming distance four. For five-bit words a
distance-four code of fixed parity has size at most two: after
translating one to zero, any two distinct weight-four words are
distance two. Thus K₃,₉ contributes at most 22 per class.

For either star companion separately, singleton words are unique
and full-star words form a distance-four code, hence at most two.
The presence of any full-star word excludes all five singleton
words at distance four, by the full Gram bit. Therefore each
star companion contributes at most 16 per class. Every C₅ needs
at least 28 halfs by the petal frame bound.

## Two more required exterior directions

Type 32 consists of a pure four-site mark on the nine-site side
of K₃,₉. Its exterior norm squared is 1/3 and charge is zero.
Cauchy and the bit force its dot with oriented K₃,₉ half exterior
to be +1/3 and with either star half exterior to be zero.
Two different K₃,₉ classes would then have mutually antipodal
projections off type 32: their squared norms become 1/4 and
their mutual dot −1/4, but both charges remain 1/4. Therefore
at most one K₃,₉ class can occur.

Type 13 marks one S₁₁ site and all of an S₁₃. It cannot use the
occupied heavy star. There its exterior dot with the heavy
representative would be +2/7, and after removing that projection
its remaining exterior would have squared norm 7/12 and charge
−7/12. Its dot with a K₃,₉ or S₁₃ C₅ exterior would be zero,
and with an oriented S₁₁ C₅ exterior would be +1/12, by the
bit and the norm bound. With this negative charge, a single
star companion would require common squared norm exceeding R'.
Indeed the two oriented charge constraints require at least the
sum of their separate common energies when their mutual dot
is nonpositive. If there were only K₃,₉ companions, choose one
on each C₅; they are orthogonal to type 13 and together need
3/16 of common squared norm in addition to its 7/12, also
exceeding R'. Hence type 13 uses the unoccupied S₁₃. Its exterior
is orthogonal to the heavy direction and has squared norm 97/84
and charge −1/84. Its dots with the oriented K₃,₉, S₁₁ and S₁₃
companions are respectively 0, 1/12 and −1/14, forced by the bit
and Cauchy; its dot with type 32 is zero.

## Exact enumeration and contradiction

Encode the three companions by bits 1, 2 and 4. Enumerate two
parity masks per source, preserving the 28-half capacity lower
bound. For each masked pattern test the at-most-one K₃,₉ class
rule and positive semidefiniteness of the exact Gram matrix of
the oriented representatives, the common direction, and the
two additional required exterior directions. Of 528 patterns
(up to permuting sources and the two parities within a source),
395 violate the K₃,₉ class rule and 132 fail the Gram test.
Only `(0,6,0,6)` remains: each C₅ uses both stars in a single
parity class and no K₃,₉ mark.

For that remaining class, singleton half words must now be
distinct *across both companions*: identical words yield full
dot at least two, including across stars where the oriented
exterior dot is 1/2. Each full-star companion contributes at
most two. If any full-star word occurs, it excludes all five
singleton words at distance four across *both* companions:
within or across star companions, opposite charge signs give
the same effective correction −1/2 to the C₅ dot.
Thus the total is at most 16 without full marks and at most
11+2+2=15 with them. Either is below 28, a contradiction.

The whole profile is excluded. Five profiles in this mixed family
remain, not the entire spectral row.
