# All-odd ordinary bipartite bases at order 325: \(10\times10\) and a side of size four

Use the [ordinary site intersection bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md). Two sites on the same side have at most one common neighbor if at least one has degree at least ten. Two degree-nine sites have either identical neighborhoods or at most one common neighbor.

## Sides of size ten

Every site has odd degree at most nine. Suppose \(m\ge80\) edges, and let \(k,l\) count degree-nine sites on the two sides. Both counts are at least five since every other site has degree at most seven. Within each side all degree-nine sites have the same neighborhood: every two nine-subsets of ten sites meet in at least eight, so the intersection bound forces equality. Thus there is a single site \(b_0\) missed by all \(k\) such sites on the first side, and a single site \(a_0\) missed by all \(l\) on the second side. In particular neither omitted site has degree nine, since it has at least five nonneighbors.

Neither \(k\) nor \(l\) can reach eight. For example \(k\ge8\) would give every site other than \(b_0\) at least eight neighbors, so each would have odd degree nine and \(l=9\). Symmetrically \(k=9\). This forces a complete \(9\times9\) block disconnected from \(a_0,b_0\); the latter must be joined to each other by their odd degrees. Hence \(k,l\le7\).

On the first side, \(a_0\) has at most \(10-l\) neighbors and all other non-degree-nine sites have degree at most seven. With \(l\ge5\), summing degrees therefore gives \(m\le9k+7(9-k)+5=68+2k\), and by symmetry \(m\le68+2l\). Thus both counts are at least six. Now \(a_0\) has odd degree at most three, giving \(m\le66+2k\); likewise \(m\le66+2l\). Thus both counts equal seven. Every non-omitted non-degree-nine site is adjacent to all seven opposing degree-nine sites, so already has all its neighbors. It follows that \(a_0,b_0\) can only be adjacent to each other. Their odd degrees force this edge, which disconnects the base. This contradiction excludes \(m\ge80\), and \(m\) is even by summing ten odd degrees on either side, so \(m\le78\).

## A side of size four

Let the other side have size \(b\), and let \(D\) be any valid upper bound on the site degrees of the four sites. A site on the \(b\)-side has degree one or three. An extra two edges beyond the count \(b\) occur for each triple of neighbors. Call one of the four sites large if it has degree at least ten, and let \(k\) be the number of large sites.
- For \(k\le1\), the sum of degrees on the four side is at most \(D+27\), assuming \(D\ge9\).
- For \(k=2\), two triples can only coexist if their intersection consists of the two nonlarge sites: they intersect in at least two sites, and any shared pair with a large site would contradict the intersection bound, as those two sites would have the two triple vertices as common neighbors. Thus if there are two triples they use the two nonlarge sites and different large sites. No third triple is possible. This gives \(m\le b+4\), also \(m\le2D+18\).
- For \(k\ge3\), two triples must share a pair containing a large site, so there is at most one triple. This gives \(m\le b+2\).

Consequently the order is at most
\[
\max\bigl(D+27,\min(2D+18,b+4),b+2\bigr).
\]
For \(D=19,b=68\) it gives 70; with \(D=15\) the immediate degree cap \(m\le4D=60\) can also be applied. The formula is useful when \(b\) is smaller. Neither result is an exclusion of an entire spectral row.
