# Pure degree-four base with five larger hosts: exact exclusion

Work in the degree-37/38 row at order 320 with roots 4,32,40 and 72 highs. The [bipartite mode table](../2026-12-06-order-320-37-38-a4-bipartite-modes/PROOF.md) gives possible other degrees \(8,10,12,14,16,18,20,22\) at an edge to a degree-four host. Assume a component is an attachment-free simple line base with one part of degree four and the other of cardinality five. Each four-host omits exactly one of the five larger hosts. For sorted larger degrees \((d_1,\dots,d_5)\) the number of four-hosts is \(t=(\sum_i d_i)/4\), and \(t-d_i\) of them omit host \(i\). Thus the roster determines the whole base up to relabeling. Since the component has \(4t\le72\) highs, each \(d_i\le t\). If any highs lie outside, their number is at least eleven by the minimum induced high degree ten. These constraints leave 35 rosters; the replay enumerates them rather than making assumptions about their realizability.

## Low masks and multiplicity caps

Use the \(Q=40I-L\) frame, as in the [pure-five exclusion](../2026-12-06-order-320-37-38-a4-no-pure-five/PROOF.md). In the component span the high vectors are the edge roots \(e_i+f_j\). The product of a projected low with every such edge is its hit bit \(x_i+y_j\in\{0,1\}\). If two larger hosts share a four-host, their coordinates differ by an integer of magnitude at most one. Every larger host shares a smaller host with at least three other larger hosts (take any smaller neighbor, which has four distinct neighbors). The overlap graph on the five larger hosts consequently has diameter at most two. The null gauge for edge products adds a common scalar on the five axes and subtracts it on the other side. Choosing minimum larger coordinate zero leaves \(x_i\in\{0,1,2\}\). For each smaller host \(j\) the possible \(y_j\) are precisely the intersection, over its four neighbors \(i\), of \(\{-x_i,1-x_i\}\). Thus these finite loops include every actual low mask.

The local square is \(\sum_i x_i^2+\sum_j y_j^2-(\sum_i x_i-\sum_j y_j)^2/(5+t)\). The projected center has square \(5t/(5+t)\) and its product with the local coordinates is \(b=(t\sum_i x_i+5\sum_j y_j)/(5+t)\). Adding \((1-b)^2/(8-5t/(5+t))\) to the local square gives the squared norm \(q_*\) in the base span plus the residual-center line. A low has full norm square three, so \(q_*\le3\). Further, since all vertices with one fixed mask have identical projections to that enlarged subspace, a group of \(f\) lows having the same mask obeys
\[
f^2 q_*\le \Big\|\sum_{\text{those lows}}q_u\Big\|^2\le3f+f(f-1).
\]
The upper bound holds because two distinct lows have \(Q\)-pairing at most one. A pattern with \(q_*>1\) therefore has multiplicity at most \(\min(248,\lfloor2/(q_*-1)\rfloor)\), and every pattern has cap 248 anyway. Finally, for a mark with hit bit \(z\), the contribution of high neighbors to its common-neighbor count with the low is the sum of the two endpoint hit counts minus \(2z\); it cannot exceed 26 for a mixed edge or 23 for a mixed nonedge by the mode table. The replay discards only patterns violating these necessary conditions or the all-zero pattern, which contributes nothing to the subsequent counts.

## Integer separation certificate

For a marked high at degree pair \((4,B)\), set \(k=36-B\), \(T=(1052-k)/2\), and \(T_H=\binom{B-1}{2}+3\). Here \(k\) is its actual mixed population and \(T,T_H\) are its total and all-high triangle counts. If \(X\) counts its one-low triangles, the same arguments as in the pure-five proof give
\[
X\ge\max\{(B-1)(32-B)+84-(88-3k),\ T-T_H-\tbinom{k}{2},\ 2(T-T_H)-26k\}.
\]
In the first term, each high neighbor contributes its codegree deficit from 30; there are \(B-1\) neighbors along the larger port with \(B-2\) common highs and three along the smaller port with two common highs. In the last two terms the mixed-neighbor count and the mixed edge cap bound the two-low triangles.

Group the marks by (degree of its large host, degree of the host omitted by its four-host). Write \(K\) for the vector of total mixed populations across these groups and \(T_{\min}\) for the vector of summed one-low lower bounds. For a single retained low mask compute the group hits \(Z\) and the group one-low triangle counts \(X_{\rm one}\): at an incident mark its latter contribution is the sum of the endpoint hit counts minus two. The JSON file assigns signed integer weights \(u\) on hits and nonnegative integer weights \(v\) on triangles to each roster. Every actual configuration would have
\[
v\cdot T_{\min}-u\cdot K
\ \le\ \sum_{\text{masks}}{\rm cap}\,\max(0,v\cdot X_{\rm one}-u\cdot Z).
\]
The left side is a lower bound on the actual combined weighted count; the right side bounds it above by allowing independent use of each mask up to its cap. The replay tables are generated using only exact rational and integer calculations, checking the opposite strict inequality for each of the 35 rosters. Thus none can occur. This is a component exclusion only.
