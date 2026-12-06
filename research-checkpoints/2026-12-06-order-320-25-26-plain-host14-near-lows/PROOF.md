# Weight-14 stars in the order-320 degree-25/26 spectra

Use the [eleven-mode table](../2026-12-06-order-320-25-26-plain-eleven-modes/PROOF.md) for attachment-free high components. A weight-14 base host can have only leaf neighbors, so it is the entire base and the high component is a clique \(C\) of size fourteen. Each high has thirteen low neighbors. For a low, write \(r\) for its number of hits in \(C\). A partial mask cannot have \(r\ge12\) by the mixed nonedge cap eleven. Projection onto the span of \(C\), with Gram matrix identity plus all-ones, uses squared norm \(r-r^2/15\). Since this is greater than three for \(5\le r\le10\), the only possibilities are \(r\in\{0,1,2,3,4,11,14\}\). Call the eleven-hit lows near lows and the fourteen-hit lows full. There is at most one full low by the low edge cap twelve.

## How many near lows are needed

At every high of \(C\), \(78\) triangles have only high vertices, the total is \(203\), and \(X+2Y\le14(13)\) for the counts with one or two lows. Thus \(X\ge68\). If there is no full low, among its thirteen low neighbors at least five are near, because the others contribute at most three each, and a near contributes ten. If there is a full low, the same bound on light hits and the full's contribution thirteen force at least three near lows. In the first case at least six near lows are needed to cover fourteen highs five times. Six would make every high be missed by at most one of those six, yet the six missed triples have eighteen total incidences, more than fourteen. Thus at least seven near lows are required without a full low. With a full low at least four near lows are required by the coverage bound. Every pair of highs already shares twelve other highs and thus at most six lows. Counting common-low pairs over the high clique yields \(55m+91F\le546\) for \(m\) near lows and \(F\in\{0,1\}\) full lows. Consequently \(7\le m\le9\) if \(F=0\), and \(4\le m\le8\) if \(F=1\).

## Exact residual coincidence and neighbor types

A near low has projected squared norm \(44/15\) and residual squared norm \(1/15\). For two near lows whose hit masks intersect in \(j\) labels, their dot after projection onto the clique span is \(j-121/15\). The full dot is zero or one, and their residual dot is bounded in magnitude by \(1/15\). Therefore \(j=8\) or 9, the two residual vectors coincide, and the near lows are adjacent exactly when their missed triples intersect (in one label). All near lows share a common residual vector \(w\) of squared norm \(1/15\).

Other high components are orthogonal to \(C\). Their high vectors of squared norm two cannot pair by one to a near low, since the pairing is only with \(w\), of magnitude at most \(\sqrt{2/15}<1\). Thus every near low has precisely eleven high neighbors in the whole graph and fourteen low neighbors.

For any low with \(r\) hits, let \(j\) be its hit overlap with a near low. Their projected pairing is \(j-11r/15\); the residual pairing is fixed across all near lows and bounded in magnitude by \(\sqrt{(3-r+r^2/15)/15}\). Testing each allowed \(r\) gives the following necessary conditions.
- A zero-hit low cannot be adjacent to a near low.
- A one-hit low shares its single hit with every near low, but is never adjacent to one.
- A two-hit low is impossible, since no overlap allows either pairing zero or one.
- A three-hit or four-hit low must share respectively at least two or three hits with each near low. It is adjacent to a near low exactly when all its hits lie in that near low's mask. Its residual pairing with \(w\) is respectively \(3/15\) or \(-1/15\).
- A full low, if present, is adjacent to every near low.

These constraints concern the attachment-free weight-14 star, not all high components. Neither whole spectrum is excluded.
