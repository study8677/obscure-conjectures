# One owner star and two C₅ parities exhaust the exterior common direction

Profile `1,19,19,22,23,23,23` has K₂,₈, two S₁₁, one C₅,
and three C₆. The exterior common squared norm is R=9/10.
Existing count certificates require a low of type 30 (C₆ owner and
a two-site S₁₁ mark), at least 14 of type 21 (positive C₅ half and
singleton S₁₁ mark), and at most 74 pure C₆ halves. All C₅ halfs
are type 21 or type 22, the latter with a full S₁₁ mark instead.
There are at least 28 halfs per cocktail component (petal frame
lower bound 9, high contribution 2, half contribution 1/4).
Thus at least one paired C₆ half occurs, since there are 3 C₆s.
Such a low also marks one site of K₂,₈; its exterior norm squared
is 7/20 and its absolute common charge 3/10.

## Owner exterior directions

Type 30 has exterior norm squared 1/3 and charge −1/6.
Two such lows using the same star have projected dot congruent
to −1/3 modulo one, hence their exterior dot is exactly 1/3 by
Cauchy and their exterior vectors coincide. Those on different
stars have integer high dot and exterior dot zero. Choose one
owner exterior vector o on each star that type 30 occupies,
at least one. Each consumes 1/12 of the exterior common
squared norm. An occupied star's representative has some C₆
as its owner source.

Types 21 and 22 have exterior norm²7/12 and charge respectively
+5/12 and −5/12. Their dot to an owner on their star is respectively
+1/6 and −1/6, by the projected star dot modulo one and Cauchy;
it is zero to an owner on the other star. After removing owner
directions their squared norms and charges are respectively
1/2 and ±1/2 on an occupied star, or 7/12 and ±5/12 on an
unoccupied one. Orient each remaining exterior by its charge
sign so its oriented charge is positive.

## The C₅ halves lie on one unoccupied star in both parities

Within an occupied star, the owner-direction dot cancels the
nonintegral star dot. The resulting exterior dot is zero between
opposite private word parities, or of magnitude 1/2 between
matching parities. A pair of opposite parities on occupied
stars is impossible even if on different occupied stars:
the exterior vectors would be orthogonal, each squared norm
1/2 and absolute charge 1/2, consuming at least 1 of common
squared norm after removing owners. Thus all halves on occupied
stars have one parity.

For a type-21/type-22 pair with the same parity, their full dot
must equal its C₅ dot minus 1/2. Indeed:
- Two occupied stars or the same occupied star give a remaining
  exterior dot ±1/2; the oriented dot cannot be −1/2, because the
  oriented charges are both +1/2. There is no integer star term
  between singleton and full marks after the fractional part
  cancels.
- One occupied and one unoccupied star give exterior dot ±1/2.
  The oriented value −1/2 would give a sum of squared norm 1/12
  and charge 11/12, impossible.
- Two vertices on the same unoccupied star have star dot +1/12,
  and their oriented exterior dot is 7/12 or −5/12. The latter
  would give a sum of squared norm 1/3 and charge 5/6, impossible.
  The former gives raw exterior dot −7/12 and total correction −1/2.
- Two different unoccupied stars cannot occur since at least one
  of the two stars is occupied.

Type-21 words on a common parity are distinct: identical words
would give C₅ dot 3/2 and the full dot would exceed one. This
follows from the same charge-sign Cauchy tests just used:
for same-star singleton marks the star fractional term is −1/12,
and same-parity oriented exterior takes 7/12, not −5/12, if
unoccupied; all other cases have effective exterior contribution
+1/2 (with a possible additional integer 1 if the site is shared).
If every C₅ half had the same parity, any type-22 word would have
a type-21 word at Hamming distance four: there are five such words
and at least 14 of the 16 words are type 21. Their full dot would
be −1, a contradiction. Then there would be at most 16 halves,
too few. Hence both parities appear.

Any paired C₆ half is exterior-orthogonal to all C₅ halves: high
projections are disjoint, its exterior dot is a bit, and the
norm product is strictly less than one. For the same reason it
is exterior-orthogonal to any owner whose C₆ source is different.
It cannot be on a selected owner's C₆: the high dot would be 1/2
and the exterior magnitude is strictly less than 1/2. So it is
orthogonal to all selected owner vectors.

If any C₅ half used an occupied star, the opposite parity would
have to be on an unoccupied star. Their remaining exterior vectors
are orthogonal, since their high dot is integral and their
exterior magnitude is strictly less than one. Together with one
owner and one paired C₆ half their common projections require
at least 1/12+1/2+25/84+9/35>9/10. This contradiction shows that
all C₅ halves are on one unoccupied star, with both parities.

## Final orthogonal capacity contradiction

Choose one oriented exterior vector from each of the two C₅
parities. Their squared norms are 7/12, charges 5/12, and mutual
dot 1/12 by the bit condition (for opposite types the raw dot
is −1/12 and flips sign under orientation). Their common
projection energy is 25/48. With the owner exterior direction,
the total is 29/48.

On the selected owner's C₆ there must be at least one pure half,
since paired halves there are impossible. Its exterior dot with
the owner is ±1/2, and it is orthogonal to the two C₅ exterior
vectors. After removing the owner projection it has squared
norm 1/2 and absolute charge at least 1/4, contributing at least
1/8 more common energy. A paired C₆ must occur in a different
source and is exterior-orthogonal to this pure half, as their
high projections are disjoint and the exterior magnitude is
less than one. It also remains orthogonal to all previous
directions, contributing 9/35. Therefore the common squared
norm is at least 29/48+1/8+9/35>9/10, a contradiction.

This excludes the entire profile, not the full degree row.
