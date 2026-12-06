# The high-root span has dimension at most 65

We use the [ordinary/attachment component separation](../2026-12-06-order-300-37-38-h80-no-mixed-attachments/PROOF.md) in the 80-high degree-37/38 spectrum. With \(Q=40I-L\), the full Gram space has dimension \(1+5+61=67\). Its top vector \(u=\sum_v q_v/40\) satisfies \(u\cdot q_v=1\) and \(\|u\|^2=15/2\).

## Abstract component rows

An isolated all-attachment host of weight \(D=14,16\) has high-span dimension \(D/2+1\) and contributes squared norm 1 to the projection of \(u\), since its host coordinate is one and its private coordinates vanish. For an ordinary component let \(s,t\) count large hosts and small ports. Its high-span dimension is \(s+t-1\), because the pure connected bipartite incidence vectors \(e_i+e_j\) span the perpendicular complement of the gauge vector \(g\) with entries \(+1\) on large hosts and \(-1\) on ports. The projection of \(u\) on that span is \(t/(s+t)\) on each large host and \(s/(s+t)\) on each port: neighboring coordinates sum to one, and the vector is orthogonal to \(g\). This contributes squared norm \(st/(s+t)<s\).

Partition each of the 20 weight multisets into groups for possible full high components. A single even host must be all-attached (weight 14 or 16). A group of even hosts with \(s\ge2\) must meet the loopless multigraph degree condition and has \(t=H/2\) degree-two ports, where \(H\) is the sum of its host weights. A single odd host has \(t=H\) degree-one ports. A multi-host odd group uses only weights 13 and 17, has at least three large hosts, and uses \(z\) ports of degree three. The other ports have degree one, so \(t=H-2z\). Necessary conditions are \(z\ge\lceil(s-1)/2\rceil\) (each three-port can connect at most three host clusters), \(3z\le H\), \(t\ge\max_i D_i\) by simplicity, and \(\sum_i\min(D_i,z)\ge3z\). We retain every row meeting these conditions, even if the actual three-port multihypergraph does not exist. All ordinary rows have \(s+t\ge14\): even ordinary groups have \(s\ge2,H\ge24\), and multi-host odd groups have \(t\ge\max D_i\ge13\).

The high components are pairwise orthogonal; write \(U=\|u_R\|^2\) for the squared norm of the projection of \(u\) to their joint perpendicular complement. The high projection has squared norm at most the total number of large hosts, which is at most six, so \(U>0\). This bounds the high-span dimension by 66. The replay removes the all-attached row by the [earlier exclusion](../2026-12-06-order-300-37-38-h80-requires-ordinary-mark/PROOF.md). Among 293 abstract rows, 52 fail the dimensional bound and seven have dimension exactly 66.

## Integer gauges and residual dimension one

For a low's projection on a pure ordinary component, solve the binary pairings \(x_i+x_j\in\{0,1\}\) by choosing an integer representative \(z\) modulo the gauge \(g\): set a starting coordinate to zero via the gauge, then connectivity gives integers. After multiplying each coordinate by its gauge sign, the variance sum is
\[
\sum_\ell (g_\ell z_\ell-\overline{gz})^2
=\frac1n\sum_{i<j}(g_i z_i-g_j z_j)^2\le3,\qquad n=s+t.
\]
If no level occurs at least \(n-4\) times, the number of pairs with unequal levels is at least \(5(n-5)\): under the occupancy cap \(n-5\), the sum of squares of occupancies is maximized by filling \(n-5\) and five. This would already exceed variance three when \(n\ge14\). Shift the majority level to zero, leaving at most four nonzero coordinates. If one has absolute value at least two and there are \(r\in\{1,2,3,4\}\) nonzeros, their pairs with zeros contribute at least \((n-r)(r+3)/n>3\). So each nonzero is \(\pm1\). At \(n\ge17\), four nonzeros would give at least \(4-16/n>3\), so at most three remain.

No negative coordinate is possible at a large host, since a \(-1\) requires positive coordinates at all at least 12 neighboring ports. A negative port requires all its incident large hosts positive. Let \((p,\ell,m)\) count positive large coordinates and positive/negative port coordinates. The projection's squared norm and inner product with the high projection of \(u\) are
\[
a=p+\ell+m-\frac{(p-\ell+m)^2}{n},\qquad
b=\frac{tp+s(\ell-m)}{n}.
\]
The replay permits every such count within the sparse bounds, with no obligation to realize individual incidences. It only checks that if any port is negative, the number of positive large hosts is at least the component's minimum port degree. An attached component of weight \(D\) gives one of the pairs \((0,0),(1,1),((1+D/2)/4,1/2)\) by its zero, full or half coordinate. Combined \(a,b\) are sums of the component pairs.

For a rank-66 high span the residual space is one-dimensional and spanned by the nonzero residual of \(u\). Therefore every low must satisfy
\[
(3-a)U=(1-b)^2.
\]
The exact rational replay checks all combined pairs for each of the seven rank-66 abstract rows. None contains a single compatible low. Hence the high-root span is at most 65, leaving 233 abstract component rows, on 18 different large-weight multisets. These are necessary rows, not realizations.
