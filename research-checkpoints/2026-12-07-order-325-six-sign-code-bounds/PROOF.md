# Six-sign constraints on paired C₆ halves

This is a partial checkpoint for the 11 remaining order-325 mixed
profiles after the [five-sign packing exclusion](../2026-12-07-order-325-five-sign-parity-packing/PROOF.md).
In the eight applicable profiles, exact visible type signatures say a
C₆ half is either pure or accompanied by one site mark of a K₂,₆ or
K₂,₈ base. Write v for the base size (8 or 10), and call the second
kind paired. The side with two sites is the small side.

For paired lows the squared exterior norm is d=1/4+1/v. Give the
larger-side mark orientation +1 and smaller-side mark orientation −1;
multiply its exterior vector by that sign. The resulting vector has
exterior charge α=1/2−2/v. A C₆ sign label is a six-bit word; for
two labels at Hamming distance j the same-component C₆ dot is
(7−2j)/4. The base dot is δ−1/v for same-side marks, with δ indicating
the same site, and +1/v for opposite sides. The full low dot is a bit.
Enumerating the two bits and imposing exterior Cauchy gives:

- Same site in the same C₆ allows distances 3, 4, 5, 6.
- Different sites in the same C₆ allow precisely distances 1 to 4
  in this pairwise test, regardless of side.
- For the same C₆, oriented exterior dot is d when the adjusted
  sign parities (side orientation times word parity) agree, and
  1/v−1/4 otherwise. For different C₆ components it is 1/v.

## Paired code cap

The labels of paired lows in one C₆ are distinct. Connect words at
distance 5 or 6. Adjacent selected labels must use the same base
site. No selected word can have two such selected neighbors:
both would then use its site and would be at distance at most 2
from each other, contradicting the same-site distance condition.

The distance-5-or-6 matrix on the six-cube is the complement map
times (identity + cube adjacency). Its Walsh characters, obtained
by taking products of the six sign coordinates, form an orthogonal
basis. The eigenvalue of a character supported on j bits is
(−1)^j(7−2j); the constant eigenvalue is 7 and the least is −5.
For the indicator of p paired words, split off its constant
component. Its quadratic form is at least 12p²/64−5p.
The induced maximum degree one bounds the same form above by p,
so p≤32.

## At most one adjusted parity and two stronger bounds

Within a class of equal adjusted parity the oriented exterior
vectors coincide, since their dot attains their common squared
norm d. If both classes occur in some C₆, the average of one
vector per class has squared norm 1/v and charge α.
A pure C₆ half from a different C₆ has exterior dot zero with
each paired vector: the projected dot is zero and the exterior
Cauchy bound is strictly less than one. A pure half in the same
C₆ has oriented dot +1/4 with one class and −1/4 with the other,
up to a simultaneous sign reversal depending on its word.
Thus any pure C₆ half is orthogonal to the average. Its squared
norm and charge are 5/4 and 1/2. Bessel's inequality for these
two orthogonal directions gives R≥vα²+1/5. In the five profiles
where a pure half is required and this bound fails, each C₆
uses at most one adjusted parity for its paired lows.

Write s,l,h for the counts of small-side paired, large-side
paired, and pure lows in one C₆. Under the one-parity condition,
the two sides use opposite ordinary word parities. There are no
distance-five edges between paired words. Pure words are distinct
when R<1: at identical signs their exterior dot would have to be
−3/4, but common-projection Cauchy gives a strict larger lower
bound. Pure words cannot coincide with partnered words or be at
distance 5 from them: the allowed dot cases of a pure/paired
same-component pair, tested against full bits, give distances
exactly 1 to 4.

Each small-side paired word has six distance-five neighbors, all
in the large-side parity half of the cube. An outside word can
be counted at most twice: its distance-five neighbors are at
mutual distance 2, so they require distinct small-side base sites.
Thus at least 3s words in that parity half are unavailable to
all pure and paired words. This gives 3s+l≤32, and also leaves
at most 32−3s−l pure words of that parity. In the other parity
half, the distance-five neighborhoods of the l large-side paired
words occupy at least l words, since each word can be a neighbor
of at most six labels. At most 32−s−l pure words occur there.
Adding yields h+4s+2l≤64.

The verifier sums these necessary bounds over all C₆ components
of each profile and replays the 23 additional exact integer count
bounds they imply. No complete profile is excluded here.
