# Excluding the final order-306 row

The [earlier exclusions](../2026-12-06-order-306-46-49-excluded/PROOF.md) leave degree pair 47/49, roots 4, 42, 51, multiplicities 4, 81, 220 and 128 highs. Set \(Q=51I-L\), and \(P=(L-42I)(L-51I)-7J\). The \(Q\) vectors have norm squares two (high) and four (low). The least-root Gram \(P\) has diagonals 28 and 20. Its edge/nonedge codegree caps are 40/35 (highs), 33/30 (mixed), and 28/27 (lows). On a mixed edge the \(P\) pairing is at most 23, so the high deficit budget \(4\cdot28=112\) gives \(k\le22\) mixed neighbors at every high. The same cubic identity gives the full triangle total \(T=924-k\).

## Only ordinary roots

Every high has at least 27 high neighbors, excluding E6 and E7; E8 is excluded by the integral-center argument for a high population greater than 36, as detailed in the [order-304 proof](../2026-12-06-order-304-final-exclusion/PROOF.md). Thus all components have ordinary generalized-line root coordinates.

Suppose an attached high occurs. The two opposite roots at its host have common high neighborhood of size \(J-2=49-k\), where \(J\) is the host weight, so \(J\le37\) from the nonedge codegree cap. Since \(k\le22\), \(J\ge29\). The *entire* local host root set spans its host coordinate and \(J-p\) other coordinates, where \(p\) is its number of attachment pairs. The number \(j=1+J-p\) of these coordinates is at least 16. Pairings of a low to the local roots are zero or one, so its local projection is integral in every coordinate or half-integral in every coordinate (use an opposite pair and then the incident roots). A half-integral projection is possible only at \(j=16\) and then exhausts the squared norm four; every coordinate has magnitude \(1/2\). In that case its host coordinate must be \(1/2\), because its sum and difference with an opposite private coordinate both belong to \(\{0,1\}\).

The full \(Q\)-center \(u=\sum_v q_v/51\) pairs by one to every full Gram vector. Its projection to the host coordinates is one on the host and zero on each private or other local coordinate, by pairing with both opposite roots and the incident ordinary roots. Therefore a saturated half-integral low would have \(u\)-pairing \(1/2\), impossible. Every low projection is integral, and its pairings with opposite attached highs are identical (their difference is an even integer). The opposite high pair would then share all 49 neighbors, contradicting cap 35. No attachment is possible.

## Ordinary local screen

At an ordinary high root the endpoint weights \(A\le B\) obey \(A+B=51-k\) and \(B\le42\) by the high edge codegree cap. Let \(t\) be the number of common neighbors of those endpoints in the simple base graph. The high-only triangle count at the root is \(T_H=\binom{A-1}{2}+\binom{B-1}{2}+t\). Inside each side, a high neighbor \(y\) shares respectively \(A-2\) or \(A-1\) highs with the mark according as its port does not or does connect to the other host; similarly on the \(B\)-side. Denote these counts by \(C_y\). The \(P\) deficit budget imposes
\[
5k+\sum_y\max(0,40-C_y-k)\le112,
\]
since on a high edge \(P\) is codegree minus 12, and at most \(k\) lows can be common. The one-low triangle count is at most \(\sum_y\min(k,40-C_y)\) by high edge codegree. It is at least \(\max(2(T-T_H)-33k,\ T-T_H-\binom{k}{2})\), by mixed-edge codegree and the maximum of \(\binom k2\) two-low triangles. Also \(T_H\le T\le T_H+33k\).

The exact screen checks these three necessary conditions for every \((A,B,t,k)\) and leaves 15 rows, all with \(A\in\{1,2\}\) and \(28\le B\le34\). Consequently every base edge joins a port of degree one or two to a large host of weight 28–34. The base is bipartite. The sum of these large host weights is exactly the number of high vertices, 128, because every high root belongs to exactly one such host.

## Weights 32–34 are impossible

Fix a large host of weight \(J\in\{32,33,34\}\), giving a high clique of size \(J\). A low hitting \(r\) of its members has projected squared norm \(r-r^2/(J+1)\le4\). Thus it hits at most four (light), or at least \(J-3\) (heavy). The minimal heavies have \(r=J-3\), with scaled residual norm square 16 (scale \(J+1\)). For two minima the overlap \(o\) is at least \(J-6\), and their scaled projected dot is \((J+1)o-(J-3)^2\). The possible scaled residual dots from an edge or a nonedge, bounded in magnitude by 16, give only the edge at \(o=J-6\), with residual dot 16. Hence the minima form a clique and any pair shares exactly \(J-6\) highs. The high overlap leaves at most \(28-(J-6)\) common low neighbors, so the minima number at most \(2+28-(J-6)\).

For \(J=33,34\), two nonminimal heavies would share at least \(J-4>28\) highs, so at most one occurs. For \(J=32\), nonminimal heavies have size at least 30. A pair can only coexist if both have size 30, share exactly 28 highs and are adjacent; they can have no common low neighbor. Thus at most two nonminimal heavies occur. The resulting total heavy counts are at most 6, 4, 3 for \(J=32,33,34\).

At a high \(x\) in such a clique, its \(P\) neighbor pairing sum is \((49-4)28=1260\). The \(J-1\) same-host highs provide a baseline \((J-1)(J-14)\), plus coactivations by low neighbors: any shared *high* lies in this clique, since the base is bipartite. There is at most one outside high neighbor (port degree \(A=1\) or 2), of pairing at most 28. The mixed pairs contribute at most \(23k\). Light coactivations cost at most \(3k\), with individual heavy excess \(r-4\) beyond that baseline. Therefore the required heavy excess is at least
\[
1260-(J-1)(J-14)-26(51-J-A)-28(A-1).
\]
For both ports this is strictly above the upper bound given by the heavy count times \(J-4\), as checked exactly.

All large host weights now lie in 28–31. Five hosts would give at least 140 highs, while four or fewer would give at most 124, contrary to 128. This excludes the last row and order 306. The whole §8 existence question is not settled.
