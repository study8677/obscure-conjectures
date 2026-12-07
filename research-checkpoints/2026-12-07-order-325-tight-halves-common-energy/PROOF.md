# Tight C₆ halves leave too little exterior common norm for C₅

Use the [tight C₆ cross-nonedge result](../2026-12-07-order-325-tight-c6-cross-nonedges/PROOF.md)
for profile `4,20,22,22,23,23`. Each C₆ has 28 pure halves,
and the two exterior spans are orthogonal.

In one pure-half set fix a word ε. Among its other 27 words,
the signed adjacency sum in each coordinate is 4 ε and the total
signed sum is −ε. Thus the missing neighbors' signed sum is −5 ε;
taking the dot with ε across six coordinates gives −30. At most
two words can be exact antipodes of ε: any three vertices with
identical signs would have exterior norms squared 5/4 and all
mutual exterior dots −3/4 (forced by the bit), yielding a negative
squared norm for their sum. Every non-antipodal word contributes
at least −4, and each antipode contributes −6. Six missing
neighbors could contribute at most 28 in magnitude in this negative
direction, so there are at least seven. The induced degree is
therefore at most 20.

The sum of the high projections in one source is fourteen times
its unit owner axis, since all signs balance. The exterior mean of
those 28 vectors has squared norm at most
`(28*3+28*20−14²)/28² = 4/7`, and common charge 1/2. The two
orthogonal exterior means together consume at least 7/8 of common
squared norm, leaving at most `97/84−7/8=47/168`.

The only earlier-allowed C₅ half types are 14–17: a singleton K₃,₉
mark on either side, a singleton S₁₃ mark or a full S₁₃ mark.
Their projections are orthogonal to pure C₆ half projections.
The full dot is a bit and their exterior norm products with each
pure C₆ are less than one, so they are exterior-orthogonal to both
pure sets. The two star alternatives, 16 and 17, would require
common squared norm at least `(3/7)²/(4/7)=9/28>47/168`, and are
impossible.

For the remaining K₃,₉ types the exterior squared norm is 7/12
and common charge is ±1/4. Orient exterior vectors by their charge
sign so the charge is always 1/4. On different C₅ sources their
oriented exterior dot is exactly 1/12: the high base dot is an
integer minus 1/12 for a same-side pair, or +1/12 for opposite
sides; use the bit and the exterior norm bound. On the same C₅
source, opposite sign-word parity also makes the C₅ dot integral,
so the same reasoning applies. In the same C₅ and same parity,
the C₅ dot is a half-integer, and the oriented exterior can only
be 7/12 or −5/12. The latter is impossible by common-projection
Cauchy: the lower bound is at least
`2(1/4)²/(47/168)−7/12 > −5/12`. Thus vectors in each
source-parity class have identical oriented exterior.

On a fixed side, identical words in one class are disallowed:
the full dot would be 2 or 3. The large side therefore supplies
at most 16 vertices per parity class. On the small (three-site)
side, any two words at the same site must have Hamming distance
four: the full dot is `2−d/2+1`. A set of length-five words
of one parity and mutual distance four has size at most two:
translate any word to zero; any two other weight-four words
are at distance two. The small side supplies at most six, for
a total of 22 per source-parity class. Each C₅ needs at least
28 halves by the petal frame bound, so both parities are present
on each of the two C₅s.

Choose one oriented exterior per class. They each have squared
norm 7/12, mutual dot 1/12, and common charge 1/4. For four
classes their sum has squared norm 10/3 and common charge one,
requiring at least 3/10 of common squared norm. This exceeds
47/168. The profile is impossible; the mixed family count is six,
not a full spectral-row exclusion.
