# Low mixed-degree exclusions in the last order-210 spectrum

The degree-27/28 candidate has positive roots 5,21,30 and
multiplicities 4,48,157. Let B=(L−21I)(L−30I)−3J=400E₅.
The high/low diagonals are 11/6. The high-edge/nonedge,
mixed-edge and low-edge/nonedge codegree caps are 19/14,
15 and 12/9. A high's total edge deficit is 55 and each
mixed edge costs at least three.

For k low neighbors at a high, the cubic Laplacian identity
gives 2T+k=477, so k is odd and at most 17. The high degree
of the mark is m=28−k and the number e of edges among its
high neighbors is at least T−15k.

## Generalized-line components

For k=1,3,5,7,9 the m common high neighbors of an attachment
and its opposite exceed the nonedge cap 14. For ordinary
marks let a≤b be their endpoint weights, with a+b=m+2.
All high degrees are odd, so the ordinary base is bipartite
by endpoint-weight parity. There are no shared leaves and
the high triangle count is at most C(a−1,2)+C(b−1,2), where
C(n,2)=n(n−1)/2. A larger host with attachments has weight at
most sixteen by the nonedge cap; a larger host with no
attachments has weight at most 21 because two of its ordinary
incidences share at least b−2 highs. A host with attachments
must have odd weight at least thirteen (minimum high degree
eleven). The lower bound on e leaves only weight pairs with
a<13. For k≤7 their larger hosts have weight above sixteen,
so both stars are pure. At k=9 the eligible larger hosts with
attachments are tested below.

At a pure large star, a low with r touched star highs has
projection norm squared r−r²/(b+1)≤3 and r≤16. Call it small
when r≤b/2, large otherwise. A small low contributes at most
s=(a−1)+max(small r−1) to its high mask. Each large low
contributes at least min(large r−1) through this star.
Each of the b−1 other star highs shares at least b−2 highs
with the mark, so has at most 19−(b−2) common lows with it.
Summing these capacities bounds the number j of large lows.
Counting the large mixed-edge codegrees and then the small
mask contributions gives at most 15j+s(k−j)+C(k−j,2) mixed
triangles. For every listed pure shape this is below T−e.

At k=9 with A attachment pairs at the larger host, each pair
removes a high triangle from the pure-star count. The listed
attachment cases have (m+2−A)/4>3, so the larger host
coordinate of a marked low cannot be 1/2, by the
[paired-coordinate calculation](../2026-12-05-order-208-rank-five-k10/PROOF.md).
At coordinate one it meets both members of every opposite
pair, so there are at most 14−(b−2) such lows. At coordinate
zero the smaller host coordinate is one, and each ordinary
big-star neighbor costs one squared unit, so the total high
mask has size at most a+1. The same mixed triangle bound
rejects the attachment cases as well.

## Exceptional components for k=1,3,5

Here m≥23, while E6 or E7 can supply at most sixteen high
neighbors at a mark by the
[E7 opposite-pair count](../2026-12-05-order-208-rank-five-k10/PROOF.md).
For E8 use the
[exact dominant-direction enumeration](../2026-12-05-order-208-rank-five-closed/PROOF.md)
and the
[signed root-pair replay](../2026-12-05-order-208-rank-six-k7-closed/PROOF.md).
The scripts enumerate directions for m and the lower bound
on e and list all exact sums of m signed members from the
28 opposite pairs. For k=1,3,5 they find respectively
1, 65 and 814 signed high neighborhoods.

Every low projects to an E8 root from an unused pair, and
its unit residual belongs to an orthogonal sign group as
proved in the order-208 replay. For each high neighborhood
the checker generates all multisets of k low projections,
allowing at most two copies of any projection (unit residual
antipodality), and checks local codegree capacities. If c is
the mask total and l=T−e−c the required low-edge count, it
needs 0≤l≤C(k,2) and c+2l≤15k. These tests reject every
multiset for k=1,3,5 before the full residual fallback.

## Exceptional components at k=7

Here m=21 still rules out E6 and E7. For E8 the finite
direction enumeration with e≥130 gives 155 dominant
directions and 47,859 signed high neighborhoods. Reflections
in the E7 perpendicular subsystem fixing the direction
partition them into 2,552 orbits, as in the
[previous orbit replay](../2026-12-05-order-208-rank-six-k9-closed/PROOF.md).
The script applies every stabilizing generator and checks
membership of all orbit images in the raw case set.

The unit residual checker uses e+c+l=235 and c+2l≤105.
Each marked low pair shares the high mark, so its additional
common-neighbor bound is eight on a nonedge and eleven on an
edge. Summing over pairs gives 8·C(7,2)+3l as the total
bound, checked with convex binomial column-load bounds among
other necessary inequalities. The exact signed residual and
codegree checker rejects all 2,552 representatives. The
ledgers record the orbit counts and entire list digests.

At this point k≥9, with E8 the only remaining family at equality. The
generalized-line cases at k=9 are rejected above and
E6/E7 cannot provide m=19.

## Generalized-line components at k=11

Here m=17 and T=233. Sum the low-pair capacities as above,
now obtaining 8·C(11,2)+3l. The checker combines the convex
binomial lower bounds for c loads across the seventeen
high columns and 2l loads across the eleven lows with
c+2l≤165. The largest possible c+l under these arithmetic
bounds is 149, hence e≥84. An attachment mark again fails
the high-nonedge cap. The ordinary weight pairs remaining
are (1,18), (2,17), (3,16), (4,15), (5,14). For attachments
at the larger host of the (4,15) pair, coordinate 1/2 is
impossible unless A=7. In the latter case at most one low
can have coordinate one, all others contribute at most
m−A=10 high-neighbor entries, and c≤115. Thus c+l≤140,
below the needed 146. For A<7 the ordinary attachment
bound of the preceding section applies.

The pure-star inequalities above reject every pair except
(5,14). Here e=84, and the convex load inequalities force
c=133, l=16. The big star contributes at most 91 mask
entries, the small side at most 44, so there are at most
two omissions across all small-side masks. At least 89
entries must come from the big star; even five large lows
could contribute at most 5·13+6·3=83. Thus there are at
least six large lows, each with at least ten big-star
neighbors. Any pair of these shares at least seven of the
thirteen big-star neighbors, at least two small-side
neighbors, and the mark. The total is at least ten, so
the low nonedge cap nine forces them to be adjacent.
Each large low therefore has at least five low neighbors
and at least twelve high neighbors within the marked
neighborhood, violating the mixed-edge codegree cap 15.
No generalized-line component can host k=11 either.

## Exceptional components at k=9

The same convex-load argument at k=9 gives c+l≤126,
so e≥234−126=108. Indeed the mixed bound is c+2l≤135,
and the marked-low-pair total capacity is 8·C(9,2)+3l.
The exact arithmetic enumeration maximizes c+l under these
constraints and the convex lower bounds. This also permits
using e≥108 in the ordinary shape check above.

At m=19, E6 and E7 supply too few high neighbors.
The E8 direction and signed-sum search with e≥108 gives
133 directions and 80,398 high neighborhoods. The exact
stabilizer-orbit calculation leaves 3,625 representatives.
The low unit residual, codegree and triangle checker returns
zero for all of them. Thus the final candidate has k≥11,
with the k=11 equality case restricted to E8 by the
preceding component arguments. Order 210 remains open.
