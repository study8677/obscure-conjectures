# Safe-block counts for the seven-side host

The [weighted-degree screen](../2026-12-07-order-324-41-43-sevenside-weight-nine/PROOF.md) forces \(k=9\) in the ordinary bipartite host whose smaller side has seven sites. Use the nine-vertex safe blocks and their adjacency identity from the [earlier block cap](../2026-12-07-order-324-41-43-sevenside-block-cap/PROOF.md). Choose \(q\) safe sites on the larger side (the argument applies to a subset). Each graph vertex has exactly \(r\) neighbors in each chosen block other than its own, or in each chosen block if it is outside all of them. A high within a block has \(7+r\) neighbors in its own block and \(r\le1\); a low within a block has \(5+r\) there.

Suppose every chosen site has host degree at least \(d\). Some small-side site \(y\) has at least \(g=\lceil qd/7\rceil\) chosen neighbors. If \(g\ge2\), choose a high \(x\) from an edge between \(y\) and one of these sites. It has a high neighbor in another chosen block. Hence \(r_x=1\), it has eight own-block neighbors, \(q-1\) neighbors in other chosen blocks, and \(36-q\) neighbors outside all chosen blocks. Its high-neighbor count is at least \(d+g-2\) from the two endpoints of its host edge in the line graph.

Take \(q=15\) or \(q=18\). No vertex of degree at most 43 outside all blocks can have \(r\ge3\), since it would then have at least \(3q>43\) neighbors. A high in another block has \(r\le1\) as above; a low in another block has \(5+qr\) neighbors in the union of blocks, so \(r\le2\). Let \(t\) of the \(q-1\) cross-block neighbors of \(x\) have \(r=2\). They must be lows, and each has at most \(41-(5+2q)=36-2q\) neighbors outside the union. Count missing edges among neighbors of \(x\) in three disjoint collections:

1. Between its eight own-block neighbors and its \(q-1\) cross-block neighbors: at least \(8(q-1)-t\) edges are absent, because \(x\) already accounts for one neighbor in its block.
2. Between those eight neighbors and its \(36-q\) neighbors outside all blocks: at least \(7(36-q)\) are absent, since outside vertices have at most two neighbors in the block, one being \(x\).
3. Between the \(t\) cross-block lows of value two and the \(36-q\) external neighbors of \(x\): at least \(t((36-q)-(36-2q))=qt\) are absent.

The total is at least \(244+q+(q-1)t\). Hence the triangle count at \(x\) is at most \(\binom{43}{2}-(244+q)=659-q\). The spectral triangle identity in the earlier block argument gives \(T(x)=640+h\), with \(h\) the high-neighbor count, so \(T(x)\ge640+d+\lceil qd/7\rceil-2\).

If \(q=18,d=1\), the upper bound is 641 and the lower bound is 642. If \(q=15,d=2\), they are 644 and 645. Therefore 18 safe sites of any degree are impossible, as are 15 safe sites of degree at least two. This narrows the candidates without excluding the entire seven-side family.
