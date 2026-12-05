# Marked ordinary edges in generalized-line components

We use the
[ten-neighbor floor](../2026-12-05-order-204-rank-six-ten-floor/PROOF.md)
and the
[exceptional/attachment exclusion](../2026-12-05-order-204-rank-six-k10-exceptional-and-cocktail/PROOF.md).
A high vertex with ten low neighbors has twelve high neighbors and
145 triangles. Every high has 8, 10 or 12 high neighbors. For an
ordinary base edge the number of high neighbors is the sum of the
two endpoint weights minus 2. A weight is the ordinary incidence
count plus twice the number of opposite attachment pairs. An
attachment at a host of weight b has b−2 high neighbors, so hosts
with attachments have even weight at least 10.

The marked base edge has weights a≤b with a+b=14. There are a−1
ordinary leaves at its smaller end, and b−1−2A ordinary leaves and
A opposite attachment pairs at its larger end. Let r count the
ordinary leaves shared by the two ends. A shared leaf has weight at
most a since its sum with b is at most 14, but its sum with a is at
least 10. Thus r=0 for a≤4. The generator ranges over all these
necessary bounds, allowing additional cases if the bounds do not
settle feasibility globally. The purely ordinary marked 1/13 case
was excluded [analytically](../2026-12-05-order-204-rank-six-k10-reductions/PROOF.md)
and need not be replayed here.

The marked root is e0+e1. The ordinary neighbors have roots
e_i+e_j with i=0 or 1 and coordinate j for the leaf; opposite
attachments have roots e1±e_j. A selected low has p0+p1=1.
For each of the 4096 low masks let its entries prescribe products
0 or 1 against the twelve neighboring roots. An ordinary left
leaf with bit u has p_j=u−p0, and a right leaf with bit v has
p_j=v−1+p0. At a shared leaf these two expressions must agree.
At an attachment pair with bits u,v we must have
p0=1−(u+v)/2 and p_j=(u−v)/2. The generator rejects inconsistent
prescriptions; if p0 is unconstrained it minimizes the rational
squared norm over that single variable. The resulting point is
the orthogonal projection on the span of the thirteen local roots:
it is the minimum-norm member of the affine solution set. Projections
of norm squared greater than 3 are dropped.

The checker selects ten low masks and their low edges, using the
nondecreasing order induced by sorting large (cardinality, mask
index) first. The residual Gram matrix has diagonal 3 minus the
projection norm squared and off-diagonal entries equal to the
edge bit minus the projection dot product. Positive semidefiniteness
is checked through exact scaled Schur steps, with zero pivots
requiring a zero row in the remaining matrix; pairwise Cauchy bounds
are imposed first. A projection of norm squared w>1 can occur at
most 1+floor((3−w)/(w−1)) times, by taking the squared norm of the
sum of the residual vectors, whose mutual products are at most
1−w. At weights 2/12 the checker also uses permutations of ordinary
right leaves, swaps inside attachment pairs and exchanges of pairs
(with an optional flip), whenever the previous low masks are fixed.
These are coordinate isometries. A lexicographically maximal sorted
mask list in any orbit passes the check: an allowed move increasing
the next mask, while fixing earlier masks, yields a strictly larger
sorted list.

The checker enforces the local codegrees and the triangle identity
e+c+l=145, for high-neighborhood size e in edges, sum c of the low
mask sizes, and l low edges. The mixed cap gives c+2l≤120, hence
e≥25. Among the ten marked lows, each low pair may have at most
9+its edge bit common neighbors, including the marked high. Thus
the sum of common neighbors in the twelve selected highs and ten
selected lows across their 45 pairs is at most 360+l. If c≥102,
the highs alone contribute at least 384 (convexity of binomial
counts across twelve columns), while l≤18. Therefore c≤101.
For each possible c the checker also uses the same convex lower
bounds on total common-neighbor loads and on total high-pair
capacity. Partial checks only increase their counted neighbors
along an extension. Every arithmetic check supplies a necessary
condition for an actual graph, so zero local survivors excludes
the corresponding marked base edge.

The certificate is deliberately limited to its listed cases.
Each row specifies a-b, A-r, the single marked-edge orbit, the
twelve high neighbors, high-subset orbits, orbits entering low
recursion, largest candidate list size, and survivors. It is a
finite checkpoint, not a Lean verification or a conjecture closure.

## Global contradiction, without replaying the three remaining local models

The low-neighbor floor gives k ∈ {10,12,14} at each of the
112 highs. Let z count highs with k=10, and let M count high–low
edges. Thus M≥12·112−2z and M is even. Evaluating the Laplacian
Rayleigh quotient on the vector constant on each degree class
and orthogonal to the all-ones vector gives
(M(1/112+1/92)le24). Hence (Mle1212) and (zge66).

Every k=10 high is an ordinary base edge of weights 2/12,
and its weight-12 host has at least two opposite attachment
pairs, by the exclusions above. Collect all such hosts, even
across different high components, and let q be their number.
Each host contributes at most eight ordinary incidences, since
at least four of its twelve incidences are attachments. No
ordinary edge can have two weight-12 endpoints: the sum of its
endpoint weights is at most fourteen. Accordingly these q
host clusters of twelve high vertices are pairwise disjoint,
and z≤8q.

Each host cluster induces a clique on twelve with its A
opposite-pair edges deleted. Its minimum internal high
degree is at least ten. Each vertex of a host cluster has
at most one high neighbor outside that cluster: an attachment
has none, while an ordinary base edge's other endpoint must
have weight at most two and can contribute at most one neighbor.
In the induced union of the q host clusters, the edges between
clusters therefore form a matching.

Let U be the q-dimensional real subspace of vectors constant
on each selected cluster and zero outside them. The quadratic
form of the within-cluster part of G=24I−L on U is at least
12 times squared norm, because the diagonal at every high is
2 and the internal average degrees are at least 10.
The between-cluster matching subtracts at most one times
squared norm, since (2xyge-x^2-y^2) on every matching edge.
Thus (v^mathsf T Gvge11|v|^2) for (vin U). With
Laplacian eigenvalues (0,3,17,24) of multiplicities
(1,6,50,147), G has only seven eigenvalues greater than 7.
If q>7, U would contain a nonzero vector orthogonal to those
seven eigendirections, whose Rayleigh quotient is at most 7.
Consequently q≤7 and z≤56, contrary to z≥66.

This excludes the last order-204 spectrum. This checkpoint
does not assume any result in the untested 2/12 models with
two through four attachment pairs. The three later orders
205–207 were already excluded, so the consecutive lower
bound becomes 208; the original existence problem remains open.
