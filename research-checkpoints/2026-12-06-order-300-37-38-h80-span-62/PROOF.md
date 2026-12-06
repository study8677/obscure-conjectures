# Three-dimensional transverse residual: rank 63 is impossible

We continue the [two-anchor replay](../2026-12-06-order-300-37-38-h80-span-63/PROOF.md) for the order-300 degree-37/38 spectrum with 80 highs. If the high-root span has dimension 63, the perpendicular space left after removing the residual top direction \(u_R\) has dimension three. The lows' transverse projections span it. As before \(U=\|u_R\|^2>0\), \(a,b\) are a low's projected squared norm and top inner product on the high span, \(\alpha=(1-b)^2/U\), and \(\tau=3-a-\alpha\) is its transverse squared norm.

## Discrete types and per-component incidence

Generate the same projected count types and dot residue classes as in the two-anchor replay. A port with a positive coordinate requires all its incident large hosts to have coordinate zero (large coordinates are nonnegative). A negative port requires all its incident large hosts to have coordinate one. Thus if \(p\) large host coordinates are positive in a component with \(s\) large hosts, a positive degree-\(d\) port needs \(s-p\ge d\), and a negative one needs \(p\ge d\). These necessary bounds apply separately to degree-three ports as well as to the component's minimum port degree. Individual adjacency assignments are not imposed; the types remain an over-approximation.

Keep a low's set of possible mixed incidences to each component, rather than just its total. This is still obtained from the selected large weights, signed port counts and the isolated-host zero/full/half cases. Discard a combined type if its total high degree is odd or exceeds 36. For each resulting type and each component, retain the minimum and maximum local incidence count over possible representatives.

## Three anchors and maximum volume

Choose three actual low transverse vectors that maximize absolute volume among all triples. They are independent. Replacing one by any other low shows that all three coordinates of every low in this basis have absolute value at most one: the replaced determinant is the original determinant times the corresponding coordinate. This supplies a necessary bound without assuming any integrality of basis coordinates.

Enumerate unordered anchor type triples (repeated types are allowed) and all mutual dots permitted by their residue classes. Their Gram matrix \(G\) must be positive definite. Enumerate candidate inner products \(v=(r,s,t)\) to the three anchors for any further low type. The condition for its squared transverse norm is \(v^\top\operatorname{adj}(G)v=\tau\det G\), and the volume bound is \(\left|\operatorname{adj}(G)v\right|\le\det G\) coordinatewise. A dot with another possible orientation \(w\) is \(v^\top\operatorname{adj}(G)w/\det G\). Use the same exact residue test to build the compatibility graph and retain its maximal cliques; every actual collection of oriented low types lies in such a clique.

## Three frame directions and separate cuts

For any basis, use the three orthogonal directions obtained by Gram–Schmidt. If the first two anchors have squared norms \(x,y\) and dot \(g\), the first two squared coefficients of a transverse vector with anchor dots \(r,s,t\) are
\[
r^2/x,\qquad \frac{(xs-gr)^2}{x(xy-g^2)}.
\]
The third is \(\tau\) minus the first two. Each of these directions is orthogonal to \(u\) and has frame energy between 10 and 34. The \(u_R\) direction has energy between \(10+4U\) and \(34+4U/5\). Across the lows, the three transverse anchor-dot sums are zero, because the sum of all Gram vectors equals \(40u\) and the highs have no residual. The top-pairing sum is \(\sum b=220-40U\).

For each component separately, its mixed cut equals \(D(40-D)\) for isolated weight \(D\), or \(40H-\sum_i d_i^2\) on an ordinary component with \(H\) base edges and base degrees \(d_i\). Bound each such count below and above by the sums of the selected low types' respective minima and maxima for that component. These inequalities are necessary even though local choices need not be jointly realizable. The old total-cut bound can additionally be used as a cheap filter.

Relax multiplicities of the oriented types in a clique to nonnegative reals of total 220. The replay uses rational row reduction to check direct contradictions: either an inconsistent equality or an inequality with a negative right-hand side and nonnegative coefficients on free nonnegative variables. For the other 114 moment systems it checks an exact rational separating form, with unrestricted equality multipliers, nonnegative inequality multipliers, nonnegative combined coefficients on counts, and a strictly negative combined right-hand side. The replay excludes every candidate for each of the seven rank-63 abstract rows. It leaves 212 abstract rows and rank at most 62, not a proof of impossibility for the spectrum as a whole.
