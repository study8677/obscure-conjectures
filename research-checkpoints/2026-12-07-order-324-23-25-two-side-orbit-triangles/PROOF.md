# Orbit triangle and class-contrast cuts for concrete two-side hosts

Use the [exact two-side mode census](../2026-12-07-order-324-23-25-two-side-exact-modes/PROOF.md) in the order-324 degree-23/25 row. For each surviving tuple, enumerate all its concrete hosts: the two distinguished sites have neighbors of classes \(\{1\},\{2\},\{1,2\}\), of sizes \(n_1,n_2,c\), respectively. All sites within each class are interchangeable. Denote the three class degrees by \(r_j=1,1,2\); denote the distinguished degrees by \(d_1,d_2\). A host is retained only if its exact signless inertia gives the prescribed mode count.

## Enumerating low gauge columns

Use the [sparse gauge bound](../2026-12-07-order-324-23-25-largest-host-screen/PROOF.md). Enumerate the two distinguished marks \(x_i\in\{-1,0,1\}\) and the positive and negative counts in each opposite class. A class mark \(z\) of positive multiplicity must satisfy \(x_i+z\in\{0,1\}\) for each distinguished neighbor \(i\); this is the actual low-to-host-high adjacency bit. Use \(A=x_1+x_2\), signed sums \(B_j\) in the three classes and \(B=\sum B_j\). With \(m\) marks the projected energy is \(e=m-(A-B)^2/v\), and the residual charge is \(y=1-(bA+2B)/v\), with \(b=\sum n_j\) and \(v=b+2\). Keep \(e\le4\) and \(y^2\le D(4-e)\), \(D=12-2b/v\).

The number \(h\) of host-high neighbors of this low is \(\sum_i d_i x_i+\sum_j r_j B_j\) and is at most 23. The high neighbors outside the host lie in the residual span, and their number is at most \(\lfloor27(4-e)\rfloor\) by the frame upper bound on that residual. Count wedges in the base-edge subset adjacent to the low: the sum of binomial coefficients of its base-site degrees counts the triangles at the low with two host highs. This count cannot exceed \(43+\min(23,h+\lfloor27(4-e)\rfloor)\) by the cubic triangle identity.

There are equality rows for the low count 103, the two distinguished signed sums \(k-d_i\), and the three class signed sums \(n_j(27-k-r_j)\). They follow by summing the edge-bit and total-degree equations. Within a class of size \(n_j>0\), the trace of the low projection onto its coordinate contrasts is the number of marks in that class minus \(B_j^2/n_j\). Its host contribution is \(r_j(n_j-1)\) and its frame floor is \(9(n_j-1)\). These are separate lower bounds, as well as the earlier total projection energy and residual charge moment bounds.

## High triangle constraints by orbit

The host-high orbit determined by class \(j\) and distinguished endpoint \(i\) has \(n_j\) vertices. Each high there has \(h_{ij}=d_i+r_j-2\) host-high neighbors, all its high neighbors. These split into two cliques with no between edges because the base is bipartite. Thus the total triangles at that high other than high-only triangles are
\[
G_{ij}=156+h_{ij}-\binom{d_i-1}{2}-\binom{r_j-1}{2}.
\]
Triangles with two low neighbors contribute at most \(\binom{25-h_{ij}}2\). The remaining host-high/low triangles must therefore total between \(n_j[G_{ij}-\binom{25-h_{ij}}2]\) and \(n_jG_{ij}\) across the orbit.

The column for a low is computed as follows: for each host edge of the orbit adjacent to it, count the other adjacent host edges in the low's neighborhood that share either endpoint. An incident selected degree \(d^\ell\) contributes \(d^\ell-1\). Sum over the orbit's selected edges using the gauge multiplicities. This counts exactly the triangles with that low and another host high incident to a high in the given orbit. Each triangle is counted once per high in that orbit, exactly as in the bound. No graph between lows is presumed.

## Exact exclusions

Each concrete host has a finite column system. Integer dual multipliers are unrestricted on the first six equality rows and nonnegative on the remaining rows (upper bounds are negated). Verify nonpositive dot with every type column. The right-hand side is affine in \(k\), so one exact verified dual can reject several levels. A profile is excluded only if every concrete host splitting compatible with its exact mode count fails. The verifier checks 2,581 dual vectors across 1,595 concrete hosts and retains 652 two-side tuples, compared with 4,370 before this step. The other side sizes and the unresolved spectral row are not altered.
