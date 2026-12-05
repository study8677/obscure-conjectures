# Degree-26/28 exceptional-component contradiction

The degree-26/28 spectrum at order 210 has positive roots
4,21,30 with multiplicities 3,62,144 and 87 high vertices.
Put (B=(L-21I)(L-30I)-3J=442E_4). Its diagonal is 3 on a
low and 11 on a high. Cauchy and the off-diagonal calculation
give high edge/nonedge and mixed edge codegree caps of
19/14 and 11. By (LB=4B), the total high deficit is 44,
and every mixed edge costs at least six; hence a high's
low-neighbor count k is at most seven. The diagonal cubic
identity gives (2T+2k=488). Write m=28−k for the high
degree. The high-neighborhood edge count e satisfies
(ege T-11k).

For an attachment the m common highs of its opposite pair
already exceed 14. For an ordinary generalized-line edge
let endpoint weights be (a_0le b_0), (a_0+b_0=m+2);
the high caps give (b_0le21) as in the
[degree-23/28 checkpoint](../2026-12-05-order-210-degree-23-28/PROOF.md).
A high neighbor on the smaller side has at most (a_0-2)
neighbors within that side and at most one across the two
sides (an ordinary shared base leaf). It shares at most k
lows with the mark. Thus the sum of deficits of the (a_0-1)
edges at the smaller side is at least
[
(a_0-1)max{0,19-k-(a_0-1)}.
]
For each k from zero to seven and every retained weight pair,
this exceeds (44-6k), the total left after the mixed edges.
The arithmetic replay checks all the pairs. No generalized-line
component can occur.

The [exceptional-root bound](../2026-12-05-order-208-first-floors/PROOF.md)
(elelfloor m^2/4floor+2m) excludes k=3 through 7.
Only high degrees 26,27,28 remain. E6 and E7 have at most
sixteen high neighbors at any mark (pairing roots in the E7
system), so all high components must be of type E8. Each
such component has size at least 33: adjacent vertices
in a component of size s, each of degree at least 26 there,
have at least (52-s) common highs, and this is at most 19.

Let (s) now denote the aggregate vector of the high roots
of one E8 component. Each selected root has product 28,29
or 30 with s. Consequently (|s|^2) is an even integer
between (28cdot33=924) and (30cdot87=2610). Use the
[same dominant Cartan enumeration](../2026-12-05-order-208-closed/PROOF.md)
as for order 208. For each direction count eligible roots
in each dot-product class. If x,y,z are their selected
counts, then (28x+29y+30z=|s|^2), each count is bounded
by its class size, and (33le x+y+zle87). The exact
recursion tests all 1,391,362 directions in the norm range.
Only one direction survives these necessary tests:
(|s|^2=1568), (s=28t) for a norm-two root t, and
(x=56,y=z=0). These coordinate facts are independently
checked by the companion Python script.

The eligible roots have product one with t and are paired
by (vmapsto t-v). A pair has product −1 and cannot be
selected together. Hence at most 28 roots can be selected,
contrary to x=56. This excludes every potential high
component and with it the degree-26/28 spectrum.
