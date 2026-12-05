# Exceptional-component exclusion

The order-210 candidate has 68 highs of degree 28. At a marked high with
thirteen low neighbors, there are fifteen other highs and 232 triangles
incident with the mark. Write e for edges among the fifteen highs, c for
total high incidences among the thirteen low masks, and l for edges among
those lows. Then e+c+l=232. The mixed-edge codegree cap gives c+2l≤195.
The low-pair codegree cap, after removing the mark, gives capacity
8·C(13,2)+3l for the additional common-neighbor counts. Combining
the latter with the convex column-load bounds gives c+l≤169 and e≥63.

In E8, write each of the fifteen selected high neighbors as v=u/2+w,
where u is the marked root. There are 28 opposite pairs of possible
w. The exact norm and directional test on the sum of the fifteen
selected w gives 132 directions, and exhaustive sign-compatible
selection gives 878,186 neighborhoods. The stabilizing reflections
give 22,607 orbit representatives. The generator checks raw-mask
membership under each stabilizing move and records row-by-row counts.

Every marked low projects to a root in an unused opposite pair.
The remaining residual is a unit vector, and residual products
are integral, so the sign-group recursion exhausts all possibilities.
The checker uses exact codegrees and e+c+l=232. The complete output
has zero surviving cases among the 22,607 representatives.

In the [high-component census](../2026-12-05-order-210-high-components/PROOF.md),
E6 and E7 were eliminated. Each of the four remaining E8 high
configurations has at least one degree-15 high, which would have
exactly thirteen low neighbors. This new exclusion therefore
eliminates every exceptional high-induced component. It does not
exclude a generalized-line high-induced component.

## Host weights after removing exceptional components

The earlier census forces generalized-line large hosts to have weight
at least ten and ordinary large hosts to have a small neighbor of positive
weight. After the mixed degree floor of thirteen, all high degrees are at
most fifteen. Thus ordinary endpoint weights sum to at most seventeen,
so every larger weight is at most sixteen. An attachment host has odd
weight at most sixteen by the opposed nonedge codegree cap and cannot
produce an even host of weight sixteen.

A weight-sixteen host would have only weight-one ordinary neighbors and
no attachments, making a K16 high component with k=13 at every high.
At a mark there are 105 high triangles, so the 232 total require 127
mixed triangles. A low touching r star vertices, including the mark,
has squared projection norm r−r²/17 at most three. Hence its high
mask has size at most two or at least thirteen. The marked high and
another star high have fourteen shared highs, allowing at most five
shared lows by the codegree cap nineteen. Across fifteen columns the
capacity is at most 75, so at most five large low masks are possible.
Summing the mixed-edge triangle cap for the large lows and counting
the contribution of the remaining small masks and small-small edges
gives at most 119 mixed triangles. This excludes weight sixteen.

All generalized-line hosts therefore have weights ten through fifteen.
Their disjoint high vertex sets cover 68 highs, and the preceding
census allows at most five hosts. Four hosts would cover at most 60,
so there are exactly five. Their candidate weight partitions are
enumerated in the companion certificate; these are only necessary
partitions.
