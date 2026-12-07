# Heavy star marks force a small triple packing

We use five of the exact lower bounds from the
[integer frequency checkpoint](../2026-12-07-order-325-integer-type-count-bounds/README.md).
In each case the specified low type marks eight leaves of exactly one
size-11 star, with no other high marks. The type is allowed to choose
which copy of the star it uses. Its squared projected norm is
8−64/12=8/3, so its exterior vector has squared norm 1/3 and exterior
common charge 1/3.

For two distinct lows of this type using the same star, if their
marks overlap in ℓ sites, their high-projection dot is ℓ−16/3.
Their full low Gram dot is a bit. Hence their exterior dot is
congruent to 1/3 modulo 1. Cauchy bounds its absolute value by 1/3,
so it is exactly 1/3 and their exterior vectors coincide.
The bit condition now says ℓ−5∈{0,1}. The complements of the
marked 8-subsets are distinct 3-subsets of the 11 sites, whose
pairwise intersections have size ℓ−5≤1. No unordered pair of
sites can appear in two complements. There are 55 pairs of sites,
and each complement uses 3, so a star hosts at most 18 of these lows.

Lows using different stars have orthogonal high projections, so
their exterior dot is a bit of absolute value at most 1/3 and
therefore zero. If s stars are used, select one exterior vector
per star. Their sum has norm squared s/3 and common charge s/3.
Cauchy with the exterior common direction of squared norm R gives
(s/3)²≤R s/3, so s≤3R for s>0. The number of stars used is also at
most the number of copies in the profile. Consequently the entire
type has multiplicity at most

    18 min(number of size-11 stars, floor(3R)).

The independent replay checks every slot signature of the affected
types and the following contradictory exact bounds:

| Profile | Type | Lower | Upper |
|---|---:|---:|---:|
| `1,18,19,19,20,23,23` | 52 | 45 | 36 |
| `1,19,19,19,19,23,23` | 27 | 71 | 54 |
| `1,19,19,19,20,22,23` | 45 | 56 | 54 |
| `4,19,19,19,23,23` | 16 | 57 | 54 |
| `4,19,19,20,22,23` | 34 | 41 | 36 |

These five entire profiles are excluded, leaving 15 in this
mixed component family only. The full row remains open.

## A sixth exclusion: two occupied size-13 stars

In `4,17,20,20,23,23`, type 40 must occur at least 29 times and marks
ten of 13 sites on exactly one star. The same argument gives squared
exterior norm 1/7, common charge 2/7, same-star overlap 7 or 8,
and a three-subset packing of at most 26 per star. Therefore both
size-13 stars are occupied. Their mutually orthogonal exterior
vectors consume 2(2/7)²/(1/7)=8/7 of the exterior common squared
norm, leaving R'=227/168−8/7=5/24.

Any low whose marks avoid these stars is exterior-orthogonal to both
heavy vectors: its high dot with either is zero and its exterior
dot is a bit, of absolute value at most sqrt(3/7)<1. The enumerated
C₆-half types all avoid both occupied stars. The paired half-and-owner
type has exterior squared norm 1/4 and common charge −1/2, impossible
by Cauchy because (1/2)²>R'/4. The pure half type has exterior squared
norm 5/4 and common charge 1/2.

Each of the two C₆ components has a half low. In its petal contrast
direction, the high frame supplies 2, while the frame lower bound is
9. Only lows making a half mark contribute there, with squared
coordinate 1/4. In fact each component requires at least 28 such lows.
As the paired type is impossible, choose a pure half in each.
Their high dot is zero. Their exterior dot is bounded below by
twice the common-axis contribution minus their squared norm,
namely 1/(2R')−5/4=23/20>1, contradicting the bit condition.

Thus the sixth profile is excluded as well and the mixed-family
count is 14. The degree row and the overall question remain open.
