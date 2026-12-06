# Rank budget at cuts at most 1978

For the remaining order-294 spectrum, the Gram matrix Q=28I−L has nonzero eigenvalues 28,25 and 7 with multiplicities 1,8 and 76, respectively. Its full root span thus has dimension 85. Different connected high components have orthogonal root spans. A pure isolated high clique on j vertices has Gram I+J and requires dimension j. A pure ordinary K₈,₂ base contributes sixteen high roots and requires dimension nine (the ten-vertex bipartite incidence span has one-dimensional kernel). An exceptional high component has actual root-system rank six or seven, since E8 is excluded and the lower ranks of type A or D are ordinary. It has at most 28 highs: the rank-one tensors of the selected roots have Gram 2I plus the high-root Gram, so are independent in a symmetric tensor space of dimension at most 7·8/2.

Suppose the ordinary high components are isolated 9-, 11- or 13-cliques and pure bases K₈,₂, with at most one 13-clique. Let s,t,u,v count these, respectively. They contribute 9,11,13,16 high vertices each at mixed degrees 18,16,14,18. By the [exceptional mixed-degree lower bound](../2026-12-06-order-294-25-26-exceptional-cut/PROOF.md) their complement has average at least 16.5, hence
`C ≥ 2013 + 13.5s − 5.5t − 32.5u + 24v.`

If u=0, then t≤6. Indeed t≥8 exceeds dimension 85. At t=7 there is room for neither a 9-clique nor a K₈,₂ component because each adds nine dimensions. The 45 remaining highs would be exceptional in at most eight dimensions, which cannot contain two exceptional components or one that large. Thus C≥2013−33=1980, impossible by the [new cut bound](../2026-12-06-order-294-25-26-cut-1978/PROOF.md). The same argument gives t≤6 when u=1.

If u=1 and v≥1, then t≤4: at t≥6 those two components and the 11-cliques alone exceed dimension 85 (13+9+66). At t=5 the used rank is at least 77, allowing no 9-clique or second K₈,₂. The remaining 38 highs would again be exceptional in at most eight dimensions, impossible. With t≤4 the cut lower bound is at least 2013−22−32.5+24=1982.5, impossible.

Thus under the stated local component list, a graph at cut at most 1978 must contain exactly one ordinary 13-clique and no K₈,₂ base component. In particular, ordinary high components cannot all be isolated 9- or 11-cliques. This is a restriction, not an existence assertion.
