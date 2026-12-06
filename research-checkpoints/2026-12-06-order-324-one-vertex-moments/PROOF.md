# One-vertex moment contradictions at order 324

Start with the [spectral and rank screens](../2026-12-06-orders-324-325-first-screens/PROOF.md). For roots \(a<b<c\), set \(V=bc,\ g=\gcd(n,V)\) and use the integral Gram matrix \(W=(n(L-bI)(L-cI)-VJ)/g\). Its nonzero eigenvalue is \(D=n(a-b)(a-c)/g>0\), on the \(a\)-eigenspace of \(L\). Consequently \(W\mathbf{1}=0\), \(W^2=DW\), and \(LW=aW\).

Fix a vertex of the degree shown in the replay, with degree \(d\) and diagonal \(A=W_{vv}\). Each possible other vertex is described by a degree class \(j\), pairing \(p=W_{vu}\), and edge bit \(z\). The enumerator uses Cauchy's inequality \((gp)^2\le(gA)(gW_{uu})\), residue \(gp\equiv -V\pmod n\), and the same edge and nonedge common-neighbor interval as the preceding rank-two proof. These are exhaustive necessary restrictions, not a characterization.

Let \(x\) be the nonnegative populations of these types. Their class counts exclude the fixed vertex, and \(\sum zx=d\). The row sum, square moment, and eigenvalue equation respectively give
\[
\sum px=-A,\qquad \sum p^2x=DA-A^2,\qquad \sum zpx=(d-a)A .
\]
The checker enumerates the entire finite list of feasible types, then takes its six exact equations and applies the signed integer multipliers in the certificate. Every combined left-side coefficient is nonnegative, but the right-hand side is strictly negative, so no population exists. The only claims are the three identified spectral exclusions, not a lower bound beyond order 324.
