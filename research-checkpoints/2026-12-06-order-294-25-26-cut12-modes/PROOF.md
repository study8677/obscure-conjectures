# Four structures for a high of mixed degree twelve

Apply the earlier [minimum mixed-degree proof](../2026-12-06-order-294-25-26-minimum-mixed-12/PROOF.md) and the [weight-14 port restrictions](../2026-12-06-order-294-25-26-14-ports/PROOF.md). An exceptional component cannot supply such a high. An attached high with k=12 must be at weight 16 and therefore in its isolated eight-pair component.

For ordinary highs use the [local star tests](../2026-12-06-order-294-25-26-minimum-mixed/PROOF.md), with A+B=16 and A≤B≤15. The same coordinate proof applies: in the case with a triangle or attachment there are at least seven noncenter coordinates, because each noncenter coordinate supports at most two of the fourteen high neighbors. This suffices to exclude half-integral center coordinates outside 1/2, while the other admissible center coordinates and pairings are treated exactly as in the earlier proof. The replay regenerates every star and verifies all 104 separating forms. It leaves 16 modes before using the established weight-14 structure. A weight-14 host with a port must be pure, and all its ordinary ports have weight two, so it has no base triangle through one of these ports (an edge joining two ports would have weights 2,2 and mixed degree 24). With those exclusions the remaining four ordinary modes are:

- A leaf at an isolated 15-clique.
- A degree-two port of a pure weight-14 host, without a base triangle at the mark.
- An edge between hosts of weights 3 and 13, without a base triangle at the mark.
- An edge between hosts of weights 5 and 11 lying in exactly four ordinary base triangles.

The last of the four ordinary modes can be eliminated by the following exact counting argument.

## Eliminate the 5–11 edge with four base triangles

There are two center axes and ten other local axes. Four common neighbor hosts have one root at each center, and six other neighbor hosts belong to the weight-11 center only. There are 55 all-high triangles at the mark: C(4,2)+C(10,2)+4. Thus its twelve low neighbors must supply at least 452−17·12−2·55=138 one-low triangles; this counts each selected root other than the mark.

For an integer-coordinate low at the mark, the center coordinates are 0 and 1. The four shared axes then each give one selected neighboring root. If the weight-11 center coordinate is 1, the six remaining axes add at most six selections. If it is 0 they add at most two, since the first center uses one unit of squared norm already. So an integer-coordinate low contributes at most ten. For a half-integral low, all 12 local coordinates must have magnitude 1/2 by its squared norm three, leaving zero coordinates outside this span. Both center coordinates are +1/2. Each negative sign among the four shared axes costs two selections, and each negative sign among the other six costs one, relative to the maximum contribution 14.

For M half-integral lows among the twelve, their aggregate weighted negative count is thus at most 4M−18, in particular M≥5. Any two of these lows have Hamming distance at least four on the ten noncenter axes: their Gram product is 3 minus half their distance, and is at most one since the lows are distinct. Thus the sum of pair distances is at least 4·C(M,2). At a column with n negative signs this sum receives n(M−n), and its weight cost is 2n or n as above. The exact finite dynamic program maximizes the sum across four weight-two and six weight-one columns under budget 4M−18. For every M=5,…,12 its maximum is below 4·C(M,2). This excludes the 5–11 mode.

Exactly three ordinary modes in the necessary list survive these restrictions. Including the attached weight-16 component gives four structures at mixed degree twelve; the full spectrum remains open.
