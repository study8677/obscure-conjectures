# The last order-150 rank-two frame (case 150A)

Degrees 27,28; roots (6,20,30) of multiplicities (2,31,116);
88 low vertices and 62 high vertices. The exact basis and
conditional-clique reduction leaves one possible support,
the final OPEN record of TAIL_150A.jsonl. Its three high
types H1,H2,H3 have squared norm 8, mutual dot -4 and sum
zero. Every low vertex has one of the six vectors ±H_i/2
and squared norm 2. The Gram matrix of the projector is
B=336 E_6=L²−50 L+600I−4J. For a distinct vertex pair,
its common-neighbor count is

  B_uv + 4 + (deg(u)+deg(v)−50) A_uv.

At a high vertex the neighbor-dot sum is 22·8. Neighbors in
its own type contribute 8 and every other neighbor at most
4, so it has at least sixteen same-type neighbors. Thus each
high type has size at least 17; all three are present (a frame
supported on at most two of these directions cannot have zero
sum and frame operator 336I with only the opposing half-vectors;
alternatively the exact population equation gives n_i≥17 when
present, and both basis types are present, while n_3=0 makes
the nonnegative population equations inconsistent). To see the
last assertion directly from the frame identity, projecting on
each H_i gives L_i=112−4h_i for the total number L_i of lows
on its axis and number h_i of highs of that type, since
336·8=16·62+48h_i+4·88+12L_i; h_i=0 would require 112 lows.

A high/high edge between distinct types is impossible. Indeed,
any same-type neighbor of its first endpoint gives a common
neighbor with the second endpoint, so must also be adjacent to
the latter (a cross-type high nonedge has zero common neighbors).
Thus the second endpoint would have at least seventeen neighbors
of one other high type, each contributing a dot deficit of 12.
Its entire deficit is only 6·8=48, with all deficits nonnegative.
Consequently there are no cross-type high edges and no vertex
can have neighbors in two distinct high types, again because
each cross-type high nonedge has zero common neighbors.

Any high type of size h≤21 must induce a clique: a same-type
nonedge would already have at least 32−(h−2)>12 common neighbors
inside its type, yet its prescribed codegree is 12. A clique
pair has codegree 18; its common low count is therefore 20−h.
In particular h≤20. For a high vertex the cubic expansion is
(L³)_ii=23848, hence if j is its number of high neighbors
then 2T_i=428+j. Thus j is even, as is its low neighbor
count. In a clique the latter count equals 29−h, so h is odd.
Every type of size ≤21, therefore, has size 17 or 19.

There is no type of size 17. In such a clique each vertex has
twelve low neighbors and a total deficit of 48, so every one
of those neighbors contributes dot 4 and is the +H_i/2 type.
Each high pair has exactly three common low neighbors. For the
positive low type neighbors, write c_v for the number of high
neighbors in this clique. Then sum c_v=204 and
sum c_v²=204+2·3·binom(17,2)=1020. Cauchy–Schwarz gives
at least ceil(204²/1020)=41 positive lows on this axis.
The squared-dot projector identity above yields 44 lows on
that axis total, so their total dot against H_i is at least
4(41−3)=152. The other 44 lows have dots at least −2 and can
subtract at most 88. But the high total dot is
8·17−4·45=−44, so zero row sum requires low total 44,
whereas it is at least 64. Contradiction.

Since the three high type sizes sum to 62, at least one is
≤20, hence is 19. The other two sum to 43, so one of them is
≤21 and must likewise be 19. Each 19-clique has ten low neighbors
per vertex and exactly one common low neighbor per pair.
Counting incidences as before gives a low-neighborhood size
at least ceil(190²/(190+2·binom(19,2)))=68.
But the low neighborhoods of two distinct high types are disjoint,
and 2·68>88. This final contradiction excludes the frame.

This is an analytic exclusion on the one support retained by
the exact finite basis/conditional-neighborhood replay.
