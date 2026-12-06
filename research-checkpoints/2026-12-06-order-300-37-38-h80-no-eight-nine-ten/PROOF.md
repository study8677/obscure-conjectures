# Excluding the entire weight-8/9/10 block by integer-pair multiplicity

Start with the [base-compatibility roster](../2026-12-06-order-300-37-38-h80-base-compatibility/PROOF.md). An ordinary base component containing weight 8, 9 or 10 has no attachments and stays within these weights. If it contains weight 9 or 10, the earlier classifications give a complete multipartite base on 12 hosts with part sizes \(3,3,3,3\), \(2,2,4,4\) or \(2,2,2,2,4\). For a pure weight-eight component, all adjacent pairs share four neighbors. Its complement on \(n\) hosts has the property that nonadjacent pairs share \(n-12\) neighbors, forcing \(n\ge12\). At \(n=12\) the complement is three-regular with no common neighbors at a nonadjacent pair; hence its components are cliques of size four and the original base has parts \(4,4,4\).

Any such base component is connected and has triangles. Its high Gram vectors are \(e_i+e_j\) at base edges, spanning the host coordinate space (the homogeneous equations \(x_i+x_j=0\) force \(x=0\)). The low projections onto that space, frame \(F\), top direction \(u\), and relation to the rank-five projector are as in the [complete multipartite rank check](../2026-12-06-order-300-37-38-h80-multipartite-rank/PROOF.md). In particular the low projection has coordinates either all integral or all half-integral. In the integral case they are 0 or 1 (a \(-1\) would force at least eight other \(+1\)'s), and the positive support is independent in the base with size at most three. The half-integral case needs \(n\le12\) by squared norm at most three, so \(n=12\), every coordinate is \(\pm1/2\), and there is no residual beyond this component.

## A simultaneous positive pair occurs at most twice

Let \(a_{ij}\) count integer lows whose projected coordinates at hosts \(i,j\) are both one. If such a low has support size three, it exhausts squared norm three and would pair by at least two with a second low containing both hosts. Hence in that case \(a_{ij}=1\). Otherwise every counted low projects to exactly those two positive coordinates. Two such lows have projected pairing two and residual squared norms at most one, so their full pairing zero or one forces residuals to be unit and opposite. Three unit vectors cannot be pairwise opposite. Therefore \(a_{ij}\le2\) in all cases.

## With no half-integral low

The ordinary edge \(ij\) has mixed degree \(40-d_i-d_j\), so \(a_i+a_j=40-d_i-d_j\) with \(a_i\) the count positive at coordinate \(i\). Connectivity and an odd cycle force \(a_i+d_i=20\). This gives \(u_i=1/2\) in each host coordinate and, as in the cited frame calculation, \(T=F|_{\mathrm{hosts}}-10I-J\) is positive semidefinite of rank at most five. Its diagonal is nine. At an adjacent pair of hosts its off-diagonal is zero, and at a nonadjacent pair it is \(a_{ij}-1\), of absolute value at most one by the simultaneous-positive bound. Therefore
\[
(\operatorname{tr}T)^2=81n^2\le 5\operatorname{tr}(T^2)\le5n(81+n-1).
\]
This is impossible at every \(n\ge12\).

## With at least one half-integral low

The base is one of the four complete multipartite forms on 12 hosts described above. For a half low the negative set lies in one part and contains at least two hosts: fewer negatives would leave more than 37 incident highs. Two different half lows' negative sets differ in 4 or 6 positions, because their full dot product is \(3-|S\mathbin{\triangle}S'|/2\). Within any one part (size at most four), two such sets must be complements in that part; there are at most two per part. Thus if there are \(r\) parts, the half count \(h\le2r\).

Every integer low's positive set now has even cardinality, because its inner product with a half low of exhausted norm must be integral. Thus nonempty integer projections have support two within one part. Write \(b_i\) for the number of half lows negative at host \(i\). Counting the mixed degree on each ordinary edge, as before, yields \(a_i=20-d_i-h/2+b_i\ge20-d_i-r\). At a host in a part of size \(s\), the pair multiplicity bound instead gives \(a_i\le2(s-1)\). In each of the four partitions choose a smallest part and use \(d_i=12-s\); the arithmetic certificate checks that the lower bound exceeds the upper bound in every case.

Consequently no host of weight 8, 9 or 10 is possible. The remaining ordinary modes are the 21-row roster; no remaining row is asserted realizable.
