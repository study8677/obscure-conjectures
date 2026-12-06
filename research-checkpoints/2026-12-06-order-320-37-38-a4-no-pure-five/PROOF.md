# No pure degree-five component is possible in the degree-37/38 row

This is a component lemma for the remaining order-320 degree-37/38 row with roots 4, 32, 40 and 72 highs. Use the [ordinary bipartite reduction](../2026-12-06-order-320-37-38-a4-no-e6-e8-nonbipartite/PROOF.md), [subsequent E7 exclusion](../2026-12-06-order-320-two-a4-no-e7/PROOF.md), and the [host mode table](../2026-12-06-order-320-37-38-a4-bipartite-modes/PROOF.md). Here a pure degree-five component means that one part of its simple base consists wholly of degree-five vertices. The other part must have degrees in {7,9,11,15} by the mode table.

## Reduction to a short roster

If the degree-five side has \(t\) vertices, the component has \(5t\) highs. The rest of the high graph is nonempty because \(5t\ne72\); each separate high component has at least 11 vertices since the minimum high induced degree is ten. Thus \(t\le12\), and the number of larger hosts \(m\) lies between five and eight, because each larger host has degree at least seven. If \(m=5\) the base is complete, and the permitted \(K_{5,7},K_{5,9},K_{5,11}\) were already ruled out by the [K5,7 proof](../2026-12-06-order-320-37-38-a4-no-K57/PROOF.md) and the [complete-component bound](../2026-12-06-order-320-complete-bipartite-budgets/PROOF.md).

First suppose \(m=6\). The degree sum over the six hosts is \(5t\), each summand is odd, and no degree exceeds \(t\). The exact roster is \((7,7,9,9,9,9)\), \((9,9,9,11,11,11)\), or \((7,9,11,11,11,11)\). The base topology is determined up to permuting the degree-five vertices: each misses one of the six, and host \(i\) of degree \(d_i\) is missed by exactly \(t-d_i\) vertices.

## All relevant low projection types

Realize the high Gram of \(Q=40I-L\) on this component using the edge roots \(e_i+f_j\), with six large axes \(i\) and \(t\) degree-five axes \(j\). The projection of any low has 0/1 edge pairings. Every pair of large axes shares a degree-five neighbor, since both degrees are at least seven and \(t\le12\). Their coordinates hence differ by integers of magnitude at most one. The null direction for the edge pairings is constant with opposite signs on the two parts. Using that gauge, let the large coordinates \(x_i\) take values in \(\{0,1\}\) with minimum zero. At a small axis, both values among its neighbors force its coordinate \(y_j=0\); a monochromatic zero neighborhood allows \(y_j\in\{0,1\}\); a monochromatic one neighborhood allows \(y_j\in\{-1,0\}\). These are all possibilities. Removing the squared gauge component gives the norm square
\[
q_*=\sum_i x_i^2+\sum_j y_j^2-\frac{(\sum_i x_i-\sum_j y_j)^2}{6+t}.
\]
The full center of the \(Q\)-frame has squared norm \(320/40=8\) and pairs to one with every vertex. Its projection has constant coordinates \(t/(6+t)\), \(6/(6+t)\) on the two parts and squared norm \(q_c=6t/(6+t)\). If the low's local center product is \(b_c=(t\sum_i x_i+6\sum_j y_j)/(6+t)\), Cauchy on the orthogonal complement implies
\[
q_*+(1-b_c)^2/(8-q_c)\le3 .
\]

Skip zero-hit patterns, which contribute zero to every later count. If a pattern has \(r_i,s_j\) hits at the two endpoints, its number of high common neighbors with the mark \((i,j)\) is \(r_i+s_j-2z_{ij}\), where \(z_{ij}\) is its 0/1 hit at that mark. This cannot exceed 26 at a mixed edge or 23 at a mixed nonedge, by the Cauchy bounds of the mode table. The script uses precisely these tests to generate a finite superset of all nonzero patterns; it does not assume independently possible patterns can coexist.

## Exact linear separation

At a mark in a host of degree \(B\), the mixed population is \(k=35-B\), the total number of triangles is \(T=(1052-k)/2\), and the high-only count is \(T_H=\binom{B-1}{2}+6\). Let \(X\) be the count of triangles through the mark with one low and one other high. The number \(Z\) with two lows is at most \(\binom{k}{2}\); also \(X+2Z\le26k\) by summing the mixed edge common-neighbor cap over its low neighbors. Finally, the projector deficit over the high neighbors equals \((B-1)(32-B)+4\cdot27-X\), because common-high counts are \(B-2\) and three on the two ports and the adjacent pairing is common-neighbor count minus eight. Its budget is \(88-3k\). Therefore
\[
X\ge\max\{(B-1)(32-B)+108-(88-3k),\ T-T_H-\tbinom{k}{2},\ 2(T-T_H)-26k\}.
\]

Group the marks by \(B\). For a single low projection, let \(Z_B\) be its total hits at marks of degree type \(B\), and \(X_B\) its one-low triangle contribution in those marks. The latter contribution at a mark is \(z_{ij}(r_i+s_j-2)\). In each of the three base cases, the supplied integer vectors \(u,v\), with \(v\ge0\), satisfy
\[
\sum_B v_B X_B\le\sum_B u_B Z_B
\]
for every retained mask. The replay verifies this pointwise with exact arithmetic. When summed over all lows, the actual hit counts equal the ledger's \(K_B\) and the triangle counts are at least its \(T_B\). The exact gaps \(v\cdot T-u\cdot K\) are strictly positive in all three cases, a contradiction. This excludes the six-larger-host case.

## Seven or eight larger hosts

From \(5t=\sum_i d_i\) with odd larger degrees, \(t\) and \(m\) have the same parity. The counts give \(t=11\) for seven hosts and \(t=12\) for eight. With seven hosts the rosters contain either four sevens and three nines, or five sevens, one nine and one eleven. With eight they contain either six sevens and two nines, or seven sevens and one eleven.

The [degree-seven star argument](../2026-12-06-order-320-37-38-a4-no-K57/PROOF.md) applies locally to any edge of type \((5,7)\): its four high pairings along the five-star all have \(P\)-value 21, since the edge's seven-star equality class and its four remaining deficit units use the entire bound. The local extension to arbitrary components is also recorded in the [degree-seven restrictions](../2026-12-06-order-320-37-38-a4-no-degree7-twins/PROOF.md). Such a pair along the five-star has codegree 29 and three common highs, hence 26 common lows. Therefore a degree-five host touching a seven-host cannot also touch an eleven-host (whose highs have mixed degree 24). A seven-host and eleven-host necessarily share a smaller neighbor, because \(7+11>t\) in these cases. The two rosters containing elevens are impossible. The same common-low count proves that whenever a five-host meets both a seven-host and a nine-host, every low hitting its nine-edge must also hit its seven-edge, since the nine-edge has mixed degree exactly 26.

For the two remaining rosters all larger hosts share pairwise at least one smaller neighbor, since \(t<14\). Thus the same gauge gives \(x_i\in\{0,1\}\) with minimum zero on the \(m\) larger axes. If \(x_i=1\) at a nine-host, then \(x_j=1\) at every seven-host: if one had \(x_j=0\), their shared smaller neighbor would force its \(y=0\), violating the last containment rule. Consequently \(u=\sum x_i\) is at least five when \(m=7\), or seven when \(m=8\). In either case fewer than five larger axes have \(x_i=0\), so \(y=1\) is impossible (it requires all five neighbors of that smaller host to have \(x_i=0\)). If \(f\) smaller coordinates equal \(-1\), their hosts omit every zero larger axis. Hence \(f\le t-7\) by using any such axis. The local squared norm is \((u+f)-(u+f)^2/(m+t)\), strictly greater than three throughout the finite ranges \(5\le u+f\le10\) for \(m+t=18\), and \(7\le u+f\le12\) for \(m+t=20\). This contradicts the low norm bound. No low projection can therefore select a nine-host in its \(x\) mask.

If a low hits a nine-edge now, its smaller coordinate is \(y=1\), so at most \(m-5\le3\) larger coordinates have \(x_i=1\). No smaller coordinate can then be \(-1\). Writing \(f\) for the number of \(y=1\) coordinates, the projected square is \(u+f-(u-f)^2/(m+t)\ge f-f^2/(m+t)\). The right side exceeds three throughout \(4\le f\le t\) for either roster. Thus this low hits at most three edges in the marked nine-star, while it hits at most the five edges of the marked five-star. It contributes at most \((3-1)+(5-1)=6\) one-low triangles at the mark. But the mixed population 26 requires at least 282 one-low triangles from the earlier projector budget, not at most 156. This rules out both remaining rosters.

All cases \(5\le m\le8\) have been excluded. Components with some smaller hosts of other degrees are not excluded by this result, and the overall spectrum remains open.
