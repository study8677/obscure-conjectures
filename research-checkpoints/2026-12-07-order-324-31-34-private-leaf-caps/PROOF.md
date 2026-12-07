# Small sides of ordinary bipartite bases in the degree-31/34 row

Use the [order-324 degree-31/34 rank-five setup](../2026-12-07-order-324-31-34-odd-component-efficiency/PROOF.md) and the [five-row intersection bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md). In an ordinary bipartite base, one side has all degrees odd and the other side all degrees even because the associated high line-graph degrees are odd. Two same-side sites of which at least one has degree ten or more have at most one common neighbor. The clique bound in that checkpoint gives maximum degree 27.

## Odd side of size at most ten; size-two classification

If an odd-degree site of degree at least ten is on a side of size a, each of its neighbors on the even side has at least one other neighbor on the odd side. Distinct neighbors cannot use the same other site, by the intersection bound. Its degree is therefore at most (a-1). In particular for (a≤10) the entire odd side has degrees at most nine, and the component order is at most (9a).

If a side has size two and is even-degree, the opposite odd sites all have degree one, so the base is disconnected. If the size-two side is odd-degree, its even opposite sites all have degree two, so the base is (K_{2,b}); the preceding odd-side bound requires odd (b≤9). Thus every size-two base is of this form, with at most eighteen edges.

## Even side with a small number of sites

For an even-degree site i of degree (d≥10) on a side of size a, call a neighbor private if its base degree is one. Every other neighbor has odd degree at least three, and is incident to at least two other sites on i's side. Each such other site can occur with i only once. Consequently at least
[
  d-lfloor(a-1)/2
floor
]
of i's neighbors are private. The d highs corresponding to edges incident to i form a clique. A private high in this clique has no high graph neighbors outside the clique. Its triangle count is therefore exactly the local setup in the [isolated-star proof](../2026-12-07-order-324-31-34-star-cap-20/PROOF.md), whether or not the other highs in the clique have additional high neighbors.

- **d=24:** even one private high is impossible. The size-24 dense/sparse split, at most one dense low, and the upper bound 381 on its triangle count hold locally for that high, below the required 383.
- **d=22:** there can be at most eighteen private highs. The size-22 argument forces at least five dense low neighbors for every private high and at least six if there is no size-17 dense low. If a size-17 dense low exists, the missed-set argument allows at most four dense lows in the whole clique, excluding even one private high. Otherwise there are at most seven dense lows, of size sixteen each, so nineteen private highs would need (19cdot6=114>112) incidences.
- **d=26:** there can be at most twenty-one private highs. The [size-26 projection split](../2026-12-07-order-324-31-34-star-and-e7-caps/PROOF.md) applies to the clique without assuming it is a whole component. A private high must have a dense low neighbor in this split, since otherwise its triangle count is at most 381 instead of 386. Any two dense lows would share at least (2cdot21-26=16) highs, so a unique dense low meets every private high. Each private high has eight further low neighbors. For two private highs, their difference vector in original vertex-index space is mapped by the high block of Q to itself: the high block is (I+{f J}) on the clique and the two private highs have zero outside-high adjacency. Positivity of (Q^2-9Q) on this contrast gives (2+|Delta|-18≥0), where (Delta) is their symmetric difference of low neighbor lists. Removing the common dense low, the two eight-element lists must be disjoint. Twenty-two private highs would therefore need 176 distinct lows, more than 172.

The even side has degrees at most 26 to begin with. For (a≤7), a site of degree 22,24,26 would have at least 19,21,23 private highs, respectively, violating the respective bounds. For (a=8,9) the same argument still rules out degrees 24 and 26. Thus the even-side maximum degree is at most 20 for (a≤7), and at most 22 for (a≤9). These are component constraints, not exclusion of the spectral row.
