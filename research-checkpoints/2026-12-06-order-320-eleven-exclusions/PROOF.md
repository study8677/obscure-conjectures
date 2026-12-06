# Order 320: forty-one residual spectra reduced to thirty

The [rank-one screen](../2026-12-06-orders-316-321-first/PROOF.md) leaves 41 integer rows. The [marked local test](../2026-12-06-orders-297-300-marked-high-exclusions/PROOF.md) excludes nine. The exact cut-moment test below excludes four, including two of those nine.

Write \(X,Y\) for the degree classes of sizes \(L,H\), degrees \(l,h\). Let \(k_v\) count the opposite neighbors of \(v\), \(C\) count the mixed edges, and \(M=\sum k_v^2\). The entries in each scaled Laplacian spectral projector give allowable common-neighbor counts for each vertex type pair, separately on an edge and nonedge, by Cauchy. The diagonal cubic identity then gives the allowed integer mixed degrees at each vertex type: filter the local triangle count by parity, bounds, and upper/lower sums of those edge-codegree caps. The resulting allowed values in each tested class form an arithmetic interval, which the replay checks.

For a proposed \(C\), the \(k_v\) in each class sum to \(C\). For an arithmetic interval an exact minimum sum of squares is achieved by using the two adjacent allowed values nearest their mean; a maximum by filling the highest and lowest values with at most one intermediate (unit balancing or unbalancing of the rescaled integer counts proves both statements). Obtain joint bounds on \(M\) by adding the two class bounds. Also, with \(W=LH/n\), the centered high indicator has norm square \(W\), \(L_{\rm graph}\)-moment \(C\), and squared-Laplacian moment \(M\). The three positive roots \(a<b<c\) force
\[
 \max((a+b)C-abW,(b+c)C-bcW)\le M\le(a+c)C-acW
\]
by comparison with the root chord lines, and \(aW\le C\le cW\).

Finally the sums of codegrees over mixed pairs, low/low pairs, and high/high pairs equal \((l+h)C-M,\ L\binom l2-lC+M/2,\ H\binom h2-hC+M/2\), respectively, by counting length-two walks through their middle vertex. Bound these sums by the allowable codegrees and by the appropriate counts of edges and nonedges. The replay intersects all constraints for each integer \(C\), requiring intra-class edge counts integral and \(M\) even because \(\sum k_v=2C\). No \(C\) survives on the four listed cut-moment rows. In total eleven distinct spectra are excluded, leaving thirty.
