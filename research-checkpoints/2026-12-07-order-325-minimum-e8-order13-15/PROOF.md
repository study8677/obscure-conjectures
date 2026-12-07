# Minimum-cost E8 sections with thirteen through fifteen highs

Use the [root coordinates and switch parity rules](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md)
and the [two-stage replay at 17–18 highs](../2026-12-07-order-325-minimum-e8-order17-18/PROOF.md).
The squared common projection cost is two. Retain a single root
per chosen complementary pair and omit the other pairs.

For an odd number of retained pairs, the orientation that makes
the induced degrees even is determined up to simultaneous
reversal (a common-vector-fixing isometry). Also require minimum
induced degree six. With thirteen retained highs, the checker
finds 6,894,720 admissible omission sets in 17 reflection orbits.
Every representative has rank seven, so none is a rank-eight
E8 component. With fifteen retained highs, it finds 7,791,840
admissible omission sets in 30 reflection orbits. One representative
has rank six, 27 have rank seven, and two have rank eight.
The two full-rank sections both have ordinary coordinates:
the exact basis-bit projection replay recovers eight orthonormal
unit projections, relative to which every retained root
has exactly two coordinates one and six zero.

For an even number of retained pairs, all reference induced degree
parities must agree, because switching changes them by a common
bit. With fourteen retained highs the orbit replay finds
630,720 eligible omissions in eight orbits. For each representative,
apply the affine deficit search with q≤3 and q<2s where q=||y||²
and s=p·y. The only central deficit projection, s∈{1,2}, is p.
For the noncentral ones a deficit fixes the orientation. After
requiring even degrees and minimum six, eight orientations
remain in the first orbit, none in the other seven. Each has
eight noncentral deficits of type (s,q)=(3/2,2) and their p−y
are orthonormal, giving ordinary coordinates for the retained
roots. So a genuinely nonordinary section has only the
deficit projection p.

At size fourteen the total deficit is at most ten, or at
most two in the genuinely nonordinary case, by the same
multiplicity argument for q=2 and s≠1. Thus the fractional
middle traces are at least 262/105 and 334/125 in the two
rows (302/105 and 374/125 in the genuinely nonordinary case).
None of these is a full spectrum exclusion.
