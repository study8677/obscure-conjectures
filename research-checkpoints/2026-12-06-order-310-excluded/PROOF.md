# Excluding order 310

The [prior spectral and rank-one screens](../2026-12-06-orders-307-310-rank-one/PROOF.md) leave seven order-310 rows. Three degree pairs, 57/60, 59/60 and 65/73, are excluded by the [ordinary marked-neighborhood cut test](../2026-12-06-orders-297-300-marked-high-exclusions/PROOF.md). All exact local cases for those rows are rechecked here.

For the 33/38 row, the least root is one and the least-root Gram \(P=(L-31I)(L-40I)-4J\) has squared norms 15 and 20 at lows and highs. A mixed pairing is integral and at most \(\lfloor\sqrt{15\cdot20}\rfloor=17\). At a high vertex the deficit budget from 20 over its full neighborhood is \(1\cdot20\) by \(LP=P\). Every mixed neighbor costs at least three, so there are at most six mixed neighbors. But there are only six high vertices, and a vertex of degree 38 can have at most five high neighbors. It would need at least 33 mixed neighbors, a contradiction.

For the remaining degree pairs 57/59, 65/68 and 69/72, the [integral maximum-basis enumeration and exact moment framework](../2026-12-06-order-304-three-small-rank/PROOF.md) generates respectively 2, 3,301 and 11 bases; at 65/68 the maximal basis is unrestricted, and for the rank-two rows it is chosen among highs as their frame trace exceeds \(S\). The supplied proof witnesses replay for every enumerated basis, each as a one-node exact exclusion. No numerical optimizer is used in the replay.

No order-310 candidate remains. With [order 308](../2026-12-06-order-308-excluded/PROOF.md) closed and order 309 already absent from the arithmetic screen, the consecutive lower bound reaches 311.
