# Two-dimensional perpendicular residual: rank 64 is impossible

Use the [rank-65 exclusion and 226-row roster](../2026-12-06-order-300-37-38-h80-span-64/PROOF.md). Assume a high-root span of rank 64 in the degree-37/38 spectrum with 80 highs. The full Gram space for \(Q=40I-L\) has dimension 67. Set \(u_R=u-\operatorname{proj}_{H}u\), \(U=\|u_R\|^2>0\). For a low \(y\), let \(a_y\) be its projected squared norm on the high span, \(b_y\) its projected pairing to \(u\), \(\alpha_y=(1-b_y)^2/U\) its squared coefficient on the \(u_R\) direction, and \(\tau_y=3-a_y-\alpha_y\). Its remaining transverse vector lives in the two-dimensional space perpendicular to the high span and to \(u_R\). The low transverse vectors span that space.

## Finite low types and dot residues

Use the sparse integer representatives for ordinary components from the [rank-66 proof](../2026-12-06-order-300-37-38-h80-span-65/PROOF.md). For each component and each permissible \((p,\ell,m)\), retain the same projection moments and the gauge numerator \(g=p-\ell+m\). For two lows with respective numerators \(g,g'\) on an ordinary component of \(n\) coordinates, their projected pairing is congruent to \(-gg'/n\) modulo one: the raw integer representatives pair integrally. On an isolated attached host, record zero, full or half state. The full/full pairing is integral, full/half is \(1/2\), and half/half is congruent modulo \(1/2\) to \((1+D/2)/4\). The half/half assertion follows by summing the products of their \(1/2\) center and their \(D/2\) signed private coordinates. The full pairing of two low Gram vectors is an integer, including when the same vertex is used twice. Subtracting all high projections and the known parallel residual pairing \((1-b_y)(1-b_{y'})/U\) gives a residue class for the transverse dot, modulo one or modulo \(1/2\). Enumerate all dots in that class allowed by \(|t_{yy'}|\le\sqrt{\tau_y\tau_{y'}}\). We do not require the full Gram entry to be specifically 0 or 1 in this pair screen; using only integrality weakens it safely.

Also retain possible total high-neighbor counts of each low type. An integral representative pairs along a base edge by the sum of its endpoint coordinates, so on an ordinary component its incidence count is the sum of its coordinates weighted by base degrees. The replay enumerates possible sums of the selected large weights and numbers of positive and negative ports of each degree. It uses a necessary check that a negative three-port requires at least three positive large hosts. It disregards the realizability of individual adjacency selections. On an isolated host the counts are \(0,D,D/2\). The combined count must be even and at most 36, since a low has even mixed degree and total degree 37. For each type it suffices to retain the smallest and largest possible count for the subsequent relaxation.

## Two anchors and exact compatibility

Choose two actual lows whose transverse vectors are independent. Their norms squared \(x,y\) and dot \(t\) have determinant \(\Delta=xy-t^2>0\). The replay enumerates every anchor type pair and every permitted dot having positive determinant. A low type of transverse norm squared \(w\) may have anchor inner products \(r,s\) only if
\[
yr^2-2trs+xs^2=\Delta w.
\]
Both anchor inner products must lie in the proper residue classes. For two oriented types \((r,s)\), \((r',s')\), their transverse dot is
\[
\frac{yrr'-t(rs'+r's)+xss'}{\Delta}.
\]
Join two oriented types only when this dot lies in their allowed residue class with the norm bound. The actual used types are pairwise compatible and their distinct orientation states are therefore contained in a maximal clique. Both formulas are just inversion of the positive definite two-anchor Gram matrix. The implementation clears denominators for all pair tests.

## Exact frame and cut boxes

For every maximal clique, apply the count, top mean, half-mask and congruence checks as before. Along either of the two perpendicular axes (the first being the unit direction of anchor one), the frame energy lies between 10 and 34, since both are orthogonal to \(u\). An oriented low contributes \(r^2/x\) on the first axis and \(w-r^2/x\) on the other. The frame energy for the \(u_R\) direction lies in \([10+4U,34+4U/5]\). The two anchor inner products sum to zero over the lows, because \(\sum_v q_v=40u\) and all high transverse components vanish. Also \(\sum b_y=220-40U\).

For a fixed abstract row the mixed cut is fixed. An isolated attachment component contributes \(D(40-D)\). An ordinary component with \(H\) base edges contributes \(40H-\sum_i d_i^2\), as edges at host \(i\) account for \(d_i^2\) in the degree sum. Enforce that this number is at least the sum of the selected types' minimum cut incidences and at most the sum of their maximum incidences. These are necessary inequalities regardless of which incidences are realized.

Relax the multiplicities to nonnegative reals. The resulting feasibility regions are bounded by their count of 220, so vertex enumeration with rational elimination is complete. The exact replay finds no feasible choice for any of the seven rank-64 abstract rows. This leaves 219 necessary abstract rows with rank at most 63 and does not assert any graph realizing one.
