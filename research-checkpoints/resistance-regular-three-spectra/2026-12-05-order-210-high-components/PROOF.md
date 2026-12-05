# High-component restrictions in the remaining order-210 spectrum

The [k=11 exclusion](../2026-12-05-order-210-final-spectrum-k11/PROOF.md)
leaves high mixed degrees 13, 15, 17, hence high-induced
degrees 15, 13, 11. There are 68 highs. As before the high
block of G=30I−L has Gram matrix 2I+A_H, and high-edge
and high-nonedge codegrees are at most 19 and 14.
The graph G has only five eigenvalues greater than nine.

## Exceptional components

E6 cannot host a high: there are only twenty roots pairing
to one with a marked E6 root, in ten opposite pairs,
while each high has at least eleven high neighbors.
In E7 or E8 every selected high is a norm-two root.
If s is the component sum, each root's product with s
is 13, 15, or 17. The squared norm of s is even and lies
between 156 and 1156, since component sizes lie between
12 and 68. With x, y, z roots of the respective types it
is exactly 13x+15y+17z.

The [earlier root-sum replay](../2026-12-05-order-208-closed/PROOF.md)
applies: enumerate all nonnegative integral simple-root
products for s inside the norm range, and retain the
count triples satisfying the exact norm identity and
eligible-root populations. There are 6 remaining aggregate
directions in E7 and 59 in E8, giving 152 total count triples.
For each triple the solver exhausts compatible roots (zero
or one pair products), checking the product-class counts,
the exact sum, and the upper high codegree capacities.
It uses a greedy coloring only as an upper bound on
the size of a remaining compatible selection. Once a
witness exists for a triple it need not count additional
witnesses for that same triple. The ledger records the
first witness as a mask and zero for an exhausted case.

The exceptional analytic case is the E8 aggregate s=13t
for a norm-two root t, with 26 roots pairing to one with t.
As at order 208, these are selected from 28 incompatible
pairs, leaving two unused pairs. A low that has any neighbor
in the component projects into E8. It must project to a
root p, and its number of neighbors there is 13(p·t)≤27.
Thus p·t=1 or 2. In the first case its projection belongs
to an unused pair, giving at most four types. In the second
case p=t, the only additional type. Each type itself occurs
at most twice by the unit-residual argument. There can be
at most ten lows touching the component, but each selected
high (high degree eleven) would require seventeen such
neighbors. This rejects the skipped triple.

The other exact search finds no E7 witness and only the
following E8 high-component count triples. They are not
claimed to extend to the low vertices.

| Degree-11 highs | Degree-13 highs | Degree-15 highs | Total |
|---:|---:|---:|---:|
| 12 | 0 | 6 | 18 |
| 19 | 0 | 3 | 22 |
| 14 | 7 | 7 | 28 |
| 12 | 15 | 1 | 28 |

## Bounds on generalized-line star hosts

The ordinary base graph is bipartite by weight parity.
For weights a≤b at a marked ordinary edge with m high
neighbors, a+b=m+2 and there are no shared base leaves.
The high-neighborhood edge count is at most C(a−1,2)+C(b−1,2),
where C(n,2)=n(n−1)/2. The mixed-edge and low-pair bounds
give necessary lower e thresholds 63, 43 and 27 for
k=13,15,17 respectively, by the same arithmetic as in the
previous checkpoint. These thresholds imply b≥8 and a<8.
If b<10, the only shapes are (a,b)=(5,8) or (4,9) at
k=17, without attachments.

For either such two-star shape, let a marked low touch
rₐ, rᵦ star vertices, counting the mark in both stars.
There are thirteen star coordinates in the root model.
If p is its first center coordinate, the other center is
1−p; the leaf coordinates have the prescribed product
0 or 1 minus their center. Therefore the projection has
squared norm given by minimizing
q·p²+(13−q)·(1−p)², where q=rᵦ+a−rₐ.
The minimum is q−q²/13. It must be at most 3, forcing
q≤4 or q≥9; call the latter masks large.

For (5,8), e=27 and T=230. The mixed bound c+2l≤255
forces c≥151. Across seven big-star columns the common-low
capacity is at most 91, so at least 60 entries must occur
in the four small columns, i.e. at most eight small-column
omissions across seventeen lows. Each large mask has
rₐ≤4, so incurs at least one omission. Every large mask
has size at most ten and every other one at most seven.
Thus c≤8·10+9·7=143, a contradiction.

For (4,9), e=31 similarly gives c≥143. Big-star capacity
is at most 96, leaving at least 47 entries in the three
small columns and at most four omissions. Large masks
have size at most eleven and the others at most six,
so at least nine large masks are necessary. At least
five of these have no small omissions, giving rₐ=4 and
rᵦ=9 since q≥9. Their projections are identical and
have squared norm 36/13. Even two such lows would have
total dot product at least 2·36/13−3>1 by the residual
Cauchy bound. This excludes the last small host.

Thus every ordinary edge has exactly one large endpoint
of weight at least ten and one small endpoint of weight
less than eight. Attachment hosts are large as well.
The corresponding large host clusters partition the
generalized-line highs. Each induces a clique with its
opposite attachment edges removed. Edges between the
clusters are disjoint cliques on the ordinary edges at
each small host, with adjacency least eigenvalue at least
−1. On the space constant on each large host cluster the
within-host high Gram form is at least eleven times
squared norm (weight ten is pure and has within Gram
row sum eleven; larger hosts have row sum at least
their weight). Hence the whole form there is at least
ten times squared norm. An exceptional component also
has constant-vector Rayleigh quotient at least thirteen.
Using these subspaces together and the five-eigenvalue
bound above, there can be at most five large
generalized-line hosts plus exceptional components in total.

These restrictions do not yet exclude the possible
assemblies of 68 high vertices.
