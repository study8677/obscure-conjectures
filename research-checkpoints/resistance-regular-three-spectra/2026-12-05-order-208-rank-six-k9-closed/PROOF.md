# Two restrictions on degree 24 with k=9

Use the [k=7 checkpoint](../2026-12-05-order-208-rank-six-k7-closed/PROOF.md)
for the codegree caps: 18/16 on high edges/nonedges, 15 on
mixed edges, and 14 on each low pair. At k=9 the mark has
m=15 high neighbors and T=198 triangles. Write e for the edges
inside the high neighborhood, c for the total of the nine low
mask sizes, and l for edges inside the marked low set.

Each pair of marked lows can have at most thirteen common
vertices in the selected highs, since they share the mark.
Summing over all 36 pairs, the sum of binomial coefficients of
the fifteen high column loads is at most 468. Convexity gives
c≤126 (at c=127 the minimum is already 476).
The mixed-edge caps give c+2l≤135. As e+c+l=198,
we need e≥68.

## Ordinary marked edges

The ordinary base is bipartite by weight parity and endpoint
weights sum to 17. Thus no shared leaves contribute high
triangles; the e≥68 requirement gives only (1,16), (2,15),
(3,14), (4,13). The small host cannot have attachments; the
larger host can have them only for odd weight at least 13
and at most 18. If it has A opposite pairs, the high triangle
count is (inom{a-1}{2}+inom{b-1}{2}-A).

For a pure star the low projection and large/small split
are as in the earlier checkpoint. Each of its b−1 ordinary
neighbors has at most 18−(b−2) available low-codegree slots
with the mark, bounding the total mask load through that
star and the number of large lows. Combining these bounds with
c+2l≤135 excludes all four pure pairs.

With A attachments a low has bigger-center coordinate 0,
1/2 or 1. Coordinate 1/2 is possible only when
((17-A)/4le3), and meets one of every pair. Coordinate 1
meets both members of every pair, so at most 16−(b−2) lows
have this coordinate. A zero coordinate meets no attachment.
For t lows with coordinate 1 and h with 1/2, the attachment
mask total is A(2t+h). The contribution through the small
star is at most 9(a−1). Each of the b−1−2A ordinary neighbors
at the big host shares at least b−2 highs with the mark, so
its available low-codegree capacity is at most 18−(b−2).
The exact integer enumeration with these bounds, c+l=198−e
and c+2l≤135, either rejects the case or forces (a,b)=(2,15)
with A∈{5,6,7}, t=3, h=6, c=79+2A and l=28−A.

In the forced cases all three mask capacity terms are attained.
In particular each marked low meets the sole small-star leaf.
For a low with bigger-center coordinate 1, its smaller-center
coordinate is zero, and its selected small-star leaf coordinate
is 1. Their combined squared norm cost, including the bigger
center, is 2. Each missed ordinary bigger-star leaf costs one
more, so it can miss at most one. It already hits both members
of each of the A attachment pairs. Consequently it has local
high mask size at least (2A+1+max(0,14-2A-1)). Its local
mixed codegree cap gives it at most one low neighbor
(and zero when A=7). The nine marked lows then induce at most
(inom62+3=18) edges, below the required 28−A≥21.
This excludes the remaining ordinary cases.

## Exceptional E7

E6 has at most ten high neighbors at a mark: among its 20
neighbors with root product 1, split into opposite pairs as
before. It cannot host a mark of high degree fifteen.
For E7 take the subsystem of E8 orthogonal to e₁−e₂ and fix
the mark (u=e_1+e_2) by Weyl symmetry. Its 32 admissible
neighbor roots split into 16 pairs. After subtracting u/2
their representative projections have frame operator (4I)
on the six-dimensional perpendicular space within E7; the
script checks this exactly in integer coordinates. The latter
perpendicular root subsystem is D6.

As in the [E7 direction argument used for E8](../2026-12-05-order-208-rank-five-closed/PROOF.md),
the sum z of fifteen selected shifted roots is a dual vector
of the perpendicular root system and may be moved into its
dominant chamber. We need (|z|^2in[107/2,60]), with
(|z|^2+225/2) even, and its top fifteen absolute scores
among the sixteen pairs must sum to at least (|z|^2).
Exactly one of 102 dominant vectors meets this, at norm
115/2 and with its score bound attained. The fifteen included
pairs and their signs are therefore forced, as certified by
the unique omitted score and the nonzero retained scores.
The script also reconstructs their sum.

The low projections lie in the E7 dual lattice because the
exceptional high roots span and generate E7. Enumerate its
dominant dual vectors of squared norm at most three, lift them
by reflections to all such vectors, and retain their products
0/1 with all the high roots (and 1 with the mark). The exact
integer-scaled local Gram and codegree checker, as in the k=7
checkpoint, finds zero solutions in the single E7 high-neighbor
case. The convex pruning here uses c≤126 and total low-pair
common-neighbor budget 468. E8 is checked separately below.

## Marked attachment

The host of a marked attachment has weight seventeen. Its opposite
is adjacent to all fifteen selected high neighbors of the mark.
In particular that opposite contributes one extra known common
high to every selected high pair, in addition to the marked
vertex and the selected common high neighbors.

Write the mark as e₀+e₁ in the host's orthonormal coordinates.
A marked low has host coordinate 1/2 or 1. At 1/2 its coordinates
in the full host span are all ±1/2, so its squared projection
norm is (18−A)/4, with A opposite attachment pairs at the host.
This is at most three only for A≥6. At coordinate 1 the low
also touches the mark's opposite, and the high-nonedge cap 16
allows at most one such low, since the opposite pair shares
fifteen highs. Thus no A below six can have nine marked lows,
and A≤8 from the seventeen-vertex host size.

For A=6,7,8 generate all low masks in the full host model.
A coordinate-1/2 mask selects exactly one of each other
opposite pair and may select any ordinary high neighbor.
A coordinate-1 mask selects both of each other opposite
pair; any missed ordinary neighbor costs one squared unit
in the projection. Generate only projections of norm squared
at most three. The full host vectors span these coordinates
because there is at least one opposite pair and each ordinary
leaf contributes its own coordinate. The same exact residual
Gram and triangle check, with the extra known common high
counted as above, rejects all three hosts. The optional prefix
symmetry reduction permutes ordinary leaves, swaps opposite
signs or permutes whole pairs while fixing the earlier masks;
they are isometries of the exact model.

Hence any k=9 case left after the preceding checks is an E8
component, not a generalized-line or E7 component.

## Exceptional E8

For an E8 mark use the E7 dominant-direction model proved at
[the k=7 checkpoint](../2026-12-05-order-208-rank-six-k7-closed/PROOF.md),
now with fifteen selected root pairs and e≥68. There are 100
dominant directions passing the score screen. Select exactly
fifteen signed roots of the 28 pairs and keep only sums equal
to the proposed direction. The enumeration returns 98,198
signed neighborhoods. For each direction, reflections in
the simple E7 roots perpendicular to that direction fix the
marked root and the sum, and permute all signed pairs. Group
the neighborhoods by the generated reflection orbits and
choose their smallest masks. The script explicitly checks
that each explored image lies in the exact enumerated set
and that all masks are covered. This leaves 3,714 local
neighborhoods to check.

Each marked low has a unit residual and its E8 projection is
a root drawn from an unused opposite pair, exactly as in the
k=7 checkpoint. The integer sign-group enumeration tests all
necessary local Gram, triangle, mixed-edge and codegree
conditions with k=9, m=15, T=198 and e≥68. Every one of the
3,714 representatives returns zero. Thus no k=9 case exists
in the remaining order-208 spectrum; every high now needs
eleven or thirteen low neighbors.
