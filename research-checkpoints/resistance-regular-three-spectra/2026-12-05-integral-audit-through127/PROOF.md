# Closing the three remaining integral spectra at order 126

After the existing exact rank-one and rank-two tests, all
remaining integral candidates in orders 126–127 have order 126
and appear in `RANK_HIGH_INPUTS.txt`.

For degrees 18 and 19 and spectrum 3,14,21, the Gram norms
are 11 and 20 and the frame scale is 594. Multiply the
interpolating projector numerator by 3 since the product
(14cdot21=294) gives (294/126=7/3).
Thus each entry of the integer Gram matrix off the diagonal
is the common-neighbor count times 3, minus 7, plus
(3(35-d_i-d_j)) for an edge. This gives the three
pair-type minima −10, −13, −16 and the congruence modulo 3.

In rank three, maximize volume over all independent row
triples. The frame identity and Cauchy–Binet give the
determinant bound
(det Gge594^3/inom{126}{3}), hence the integer bound 644.
In rank four, the 16 low rows have total squared norm
(16cdot11=176<594). The high rows span rank four and a
maximum-volume basis chosen from those 110 high rows has
[
det Gge594^3(594-176)/inom{110}{4},
]
by the same complement-energy argument used in the
[order-108 proof](../2026-12-05-integral-audit-through111/PROOF.md).
This gives the integer lower bound 15,175.

For degrees 25 and 26 and spectrum 3,21,28, the rank-three norms
are 25 and 34 and the scale is 1,350. The 26 low rows have
total squared norm 650, so the 100 high rows span the image
and provide a maximum-volume basis with
(det Gge1350^2(1350-650)/inom{100}{3}), giving 7,890.
The pair minima, obtained from the same common-neighbor formula
with factor 3 and off-diagonal constant −14, are −17, −20, −23.

For each case we enumerate all canonical bases with those
limits, the determinant square-class necessity, and the exact
norm constraints on the row profiles. The all-row maximum
volume imposes the component bound one on every row; the
all-high version imposes it only on the high rows. The replay
applies the existing exact moment and projection bounds and
checks every rational certificate using integer arithmetic.
The numerical solver was used only for certificate discovery.
