# Odd ordinary \(10\times12\) and \(10\times14\) bases: cap 82

Use the [ordinary site-pair intersection bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md) and the odd site cap of 15, established for [32/33](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md) and [36/37](../2026-12-07-order-325-odd-hubs-cap15/PROOF.md). Let the two sides have sizes 10 and \(b\in\{12,14\}\). Suppose the edge count is \(m\ge84\).

If a site of the size-ten side has degree \(s\ge11\), then every other site on that side has at most one neighbor in its neighborhood, so has degree at most \(b-s+1\). Consequently \(m\le s+9(b-s+1)\le11+9(14-11+1)=47\), impossible. Thus degrees on both sides are at most nine, by odd parity (on the \(b\)-side this follows from having at most ten neighbors).

At least seven of the ten sites have degree nine, since at most six would give at most \(6\cdot9+4\cdot7=82\) edges. All such sites have the same nine-neighbor set \(C\), since two nine-subsets of at most fourteen sites intersect in at least four, making their neighborhoods identical by the degree-nine rule. If eight or more of the ten have degree nine, all sites in \(C\) have degree nine: they have at least eight neighbors and odd degree at most nine. These nine sites of degree nine on the \(b\)-side in turn have identical nine-neighbor sets on the size-ten side. All nine sites in that common neighborhood then have degree nine, and they form a \(9\times9\) complete bipartite block with \(C\). No other edge can touch this block, since both sides already have degree nine, contrary to connectedness. Thus exactly seven sites have degree nine on the size-ten side. The other three have degree seven, and \(m=84\), since that is the maximum with seven degree-nine and three remaining sites.

Each of the \(b-9\) sites outside \(C\) has degree at most three; each in \(C\) has degree seven or nine. If \(l\) count the degree-nine sites of \(C\), then
\[
84\le 9\cdot7+2l+3(b-9).
\]
For \(b=12,14\) this forces \(l\ge3\). Their nine-neighborhoods are identical on the size-ten side, so they omit a single site \(z\), necessarily not among the seven degree-nine sites there (which connect to all of \(C\)). The other sites of \(C\), of degree seven, are adjacent only to the seven degree-nine sites. Thus \(z\) has no neighbors in \(C\), giving degree at most \(b-9\le5\), a contradiction to its required degree seven. Finally \(m\) is even by the sum on the size-ten side, so \(m\le82\).
