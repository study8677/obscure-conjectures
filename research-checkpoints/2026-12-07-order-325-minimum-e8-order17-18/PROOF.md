# Minimum-cost E8 sections with 17 and 18 highs

Use the [switch and root section setup](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md)
and the [19-high calculation](../2026-12-07-order-325-minimum-e8-order19/PROOF.md).
The squared common projection is two. Each of the 28 complementary
pairs supplies at most one high. A section with 17 or 18 highs
omits 11 or 10 pairs, respectively.

For an odd number of selected pairs, the all-even orientation is
unique up to simultaneous reversal, which is a p-fixing isometry;
we additionally require minimum induced degree six. For an even
number, the reference degrees must have a common parity because
switching changes their parity by a uniform bit. The exact C++
checker enumerates the corresponding masks, then computes their
orbits under the 63 section reflections. The fixture is generated
from the E8 roots by the separate Python script. Reflection maps
preserve eligibility, hence the traversal covers precisely the
eligible orbits. The switch orientation recorded for each odd
representative is checked also in the second stage.

The 17-high case has 9,307,872 eligible omissions in 33 orbits.
Seventeen have rank seven. For each of the sixteen rank-eight
representatives, solve all bit systems on a retained independent
basis. There are eight unit projected patterns pairing to 1/2
with p and to bits with all retained roots; they are orthonormal
and every root has exactly two coordinates one and the others
zero in this basis. Thus every rank-eight section at this size
has ordinary coordinates.

At 18 highs there are 206,976 parity-compatible omissions in
six orbits. For each representative, run the affine calculation
of deficits q<2s, q≤3, where s=y·p and q=||y||². It is complete
for rank eight by the full-rank argument in the 24-high proof.
The only applicable deficit with s in {1,2} is y=p. All others
force their entire orientation. Retaining only orientations
with even degrees and minimum degree at least six gives
8, 44, 44, 72, 72 and 72 masks with a noncentral deficit in
the six orbits. Every such mask has eight deficits of type
(s,q)=(3/2,2); the eight p−y are orthonormal and put the
retained roots into ordinary coordinates. Thus a genuinely
nonordinary 18-high section can only have p as a deficit.

Every q=2 projection of s≠1 has multiplicity at most one by the
opposite-unit-residual argument in the earlier proof. The combined
deficit from q≥2s is therefore at most ten for any rank-eight
section at size 18, and at most two in a nonordinary section.
The trace comparison gives 262/105 and 334/125 in the two rows
(302/105 and 374/125 when genuinely nonordinary). Neither entire
spectral row is excluded.
