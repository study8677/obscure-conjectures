# One occupied heavy star in profile 4,19,20,20,22,22

The [previous count and packing bounds](../2026-12-07-order-325-small-base-packing-bounds/PROOF.md)
require a low of type 38, with a pure 10-of-13 star mark. Its
exterior squared norm is 1/7 and its common charge is 2/7.
By the [heavy-star argument](../2026-12-07-order-325-star-complement-packing/PROOF.md),
there is only one exterior vector for each occupied star; vectors of
different occupied stars are orthogonal. Here there are two possible
stars, so choose one representative on each occupied star. This
produces exactly two cases: one or both stars occupied.

## Restrictions on the single C₅ half types

Types 27 and 28 mark a C₅ half and respectively one or all 13 sites of
an S₁₃. Their exterior squared norms are both 4/7, with charges +3/7
and −3/7 respectively. If their S₁₃ is occupied by the heavy type,
the dot with its selected exterior vector has magnitude at most 2/7.
The high dot is congruent to −5s/7 modulo one for s=1 or 13 sites.
Thus the exterior dot is exactly −2/7 for s=1, and +2/7 for s=13.
Equality in Cauchy forces the exterior vectors to be respectively
−2 or +2 times the heavy vector, with charges −4/7 or +4/7, a
contradiction. These types cannot use an occupied star.

With one heavy star, their exterior vectors are orthogonal to its
direction, leaving common squared norm 31/42. For either type
separately, within a C₅ its private five-sign words are distinct:
identical signs give high dot at least 3/2−1/14, and the
common-projection exterior lower bound with R'=31/42 keeps their full
dot strictly above one. Across distinct source/parity classes the
exterior dot is 1/14, since all use the one other S₁₃. Three classes
would therefore require common squared norm at least 27/35 by
Cauchy on three representatives. This exceeds 31/42, so each type
has at most 32 vertices. If both stars are occupied, both types are
absent.

## Exact anchored count system

For every other low, enumerate the number s of marked sites on each
occupied star, its overlap j with the selected 10 marked sites, and
its adjacency bit b to each selected heavy representative. The
exterior dot with that representative is 5s/7+b−j. Remove all these
orthogonal exterior projections at once, and check Cauchy against
the remaining common direction. This is a necessary test even
though the individual overlap choices need not be jointly realizable.

Split the usual frequency variables into these finite categories,
subtracting the selected heavy vertices from the required totals.
Each occupied star has 13 highs each with 25 low neighbors. Thus
other lows contribute 315 marks on that star, and 240 incidences
on the representative's marked sites. They give it exactly
26 low neighbors. Their exterior dot sum is 11, by subtracting its
own 1/7 from 39 times its common charge; another selected heavy
representative has exterior dot zero. Their squared exterior dot
sum obeys the frame bounds obtained from
9I+30PPᵀ/C≤F≤34I+5PPᵀ/C, C=25/3, after subtracting the representative's
own squared dot.

The replayer constructs the exact linear system. One dual rules
out the case of two occupied stars. Six further exact duals in the
single-star case show that types 6, 13 and 32 must occur and types
12, 15 and 21 cannot occur. In particular the heavy type is bounded
by 26. The entire profile is not yet excluded.
