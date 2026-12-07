# Upper triangle bounds for a high represented by a host edge

Work in the same order-324 degree-23/25 spectral row and ordinary bipartite host of size at least 20. A host edge has endpoint degrees d,e and represents a high vertex. Its h=d+e−2 high neighbors split into two cliques of sizes d−1 and e−1. There are no high edges crossing the cliques, because the underlying host is bipartite and the two relevant sets of base edges have disjoint endpoints. Other host components contribute no high neighbors. The high has l=25−h low neighbors. By the cubic triangle identity, it is on 156+h triangles.

By the [eleven-clique obstruction](../2026-12-07-order-324-23-25-weighted-site-degree-cap), any low neighbor of this high has at most nine additional neighbors in either endpoint clique. Bound low-low edges among the l neighbors by the full binomial coefficient. This makes the total number of triangles at most
$$
\binom{d-1}2+\binom{e-1}2
+l\big(min(9,d-1)+min(9,e-1)\big)+\binom l2.
$$
With the previous bounds d,e≤17 and de≤145, the exact finite scan shows de≤132. The [same Jensen argument as before](../2026-12-07-order-324-23-25-largest-host-screen/PROOF.md) gives N²≤132ab.

There is a sharper bound for a given weighted level k of the d endpoint. Gauge support is bounded by L (five for host sizes 20 through 25, otherwise four). If d<L, use at most l(d−1) mixed adjacencies at this endpoint. If d≥L, the endpoint cannot be marked negatively, since all its d neighbors would have to be positive. Exactly k−d lows mark it positively, as the weighted level is its ordinary degree plus its total signed marks. In particular k≥d and the unmarked-site result forces k=d if d≥L+10. If a low neighbor does not positively mark this endpoint, its bit on an incident host edge comes from a positive mark at the opposite site. It can select at most L such edges, including the edge giving the distinguished high. Put u=min(d−1,L−1). At this endpoint the mixed adjacency upper bound is therefore
$$
l u + min(l,k-d)\big(min(d-1,9)-u\big).
$$
Use level 27−k for the other endpoint. Replace both mixed terms in the generic bound by these sharper ones. A pair that fails either bound cannot occur.

For each possible pair x,y of maximum site degrees on the two sides, a degree-x site has x neighbors whose degrees are at most y and at most the largest neighbor degree allowed for x at level k. All b−x other opposite sites have degree at most y. Summing their degree caps bounds N, and the same test applies in the other orientation. Every genuine shape has a maximum-degree pair in the checked ranges, from the ceiling mean degree to the earlier weighted degree cap. Exclude a tuple only if no pair survives or the global product bound fails. The exact checker compares the exclusion digest and its counts against the certificate.
