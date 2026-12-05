# Order 184, degrees 27 and 30: a tetrahedral last case

The exact moment replay leaves four low types u_i, each with 13
vertices, and four high types 2u_i, each with 33 vertices. The
u_i have squared norm 3 and pairwise inner product -1. Their sum
is zero; their only linear relations are multiples of that relation.

For a high vertex, the eigen-neighbor dot equation with its own
low direction reads 162. Every same-type high neighbor contributes
6, every other neighbor at most 3. At degree 30, at least 24 neighbors
therefore have its own high type. Any two different high types have
Gram dot -4. The common-neighbor identity, with off=4 and y+z=55,
says they have exactly 5A common neighbors for adjacency indicator A.
Thus if v,w are adjacent high vertices of different types, each of
the at least 24 high neighbors of w of w's own type shares w as a
common neighbor with v and must also be adjacent to v. This gives v
at least 25 neighbors not of its own type, a contradiction.

For a high vertex of type i let b be its own high neighbors and let
a be its own low neighbors. The counts of other low types must all
equal some integer T>=0, because the eigen-neighbor vector equality
has right side 54u_i and the only dependence is sum u_i=0. Hence
2b+a=54+T and b+a+3T=30. These give a+7T=6, so T=0, a=6, b=24.
In particular no high vertex is adjacent to a low from another type.

For a low vertex of type i now write b,a for the neighbors of its
paired high type and own low type respectively. The same argument
gives 2b+a=24+T and b+a+3T=27 for T>=0. Thus b=4T-3 and a=30-7T.
Since a>=0, T<=4 and b<=13. The number of edges between the
corresponding high and low classes is therefore at most 13*13=169
from the low side, but is exactly 33*6=198 from the high side.
This excludes the last order-184 case.
