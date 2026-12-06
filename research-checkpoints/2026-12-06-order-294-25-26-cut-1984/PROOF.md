# Third spectral moment excludes the 1986-edge mixed cut

Let C be the mixed cut of the last order-294 spectrum. Use the [mixed-degree floor fourteen](../2026-12-06-order-294-25-26-minimum14/PROOF.md), [cut cap 1986](../2026-12-06-order-294-25-26-cut-1986/PROOF.md), and notation x, w and E from those proofs. Put z₇=376156−189C−7E. The spectral identities give z₇≥0, the high and low sums of w equal −z₇/7 and z₇/7, and ||7w||²=882z₇. Each coordinate can be written w_i=a_i+1/7. At a high of mixed degree k, its integer part a_i is
`49−5k − Σ_{high neighbors} k' + Σ_{low neighbors} h'`;
at a low of mixed degree h it is
`−35+6h − Σ_{high neighbors} k' + Σ_{low neighbors} h'`.
This follows by expanding w=(Laplacian−3I)(Laplacian−28I)x. Both integer parts are odd: high k and k' are even, high vertices have an even number of low neighbors, and low vertices have an even number 25−h of low neighbors, each h' odd. We use b_i=(a_i−1)/2 integral, so 7w_i=14b_i+8.

For each degree histogram and source group of m identical degrees, bound its two aggregate neighbor-degree sums independently. A target group of size n and given degree contributes at most n times the smaller of (i) its own neighbor count into the source side and (ii) the number m of source vertices, reduced to m−1 when it is the identical group. Fill these capacities in ascending or descending degree order to obtain safe lower and upper degree totals for the fixed number of source incidences. Subtract their appropriate extremes to bound the group sum of a, then restrict to sums of the form m+2·Σb.

If a group of m integer b values sums to S=mj+r with 0≤r<m, the minimum possible squared norm in scaled coordinates is (m−r)(14j+8)²+r(14j+22)², by balancing the entries. To minimize across groups on one side, clamp j·m to each group's interval and take the largest j for which the sum is at most the required class total, unless that total is already the sum of all upper endpoints. All remaining increments then have the same marginal cost (14j+22)²−(14j+8)², by the convex formula. Compare the sum of the two class minima to 882z₇. This is a necessary test only; intervals need not be simultaneously realizable.

The replay enumerates all high/low histograms obeying the populations, parity and degree moment budget, and produces 13 surviving pairs out of 9,534 at C=1986. Each has at most four highs of mixed degree fourteen. Thus at this cut an ordinary high of mixed degree fourteen cannot belong to an isolated weight-13 clique (13 such highs) or occur at a weight-12 host (12 such highs); the [three-mode ledger](../2026-12-06-order-294-25-26-k14-more-triangles/PROOF.md) leaves only the weight-3/11 possibility among ordinary edges. The third moment below excludes all thirteen.

## Third spectral moment excludes every survivor

Let L be the Laplacian and use x as above. The spectrum gives
`xᵀL³x = 52 xᵀL²x − 735 C + 1764 ||x||²`:
on the complement of the constants the roots are 3,21,28. Here xᵀL²x=58C−59732+E and 1764||x||²=6·122·172. The vector z=(L−27I)x/2, up to adding a constant, has integer entries (k−16)/2 on highs and (11−h)/2 on lows. Its energy satisfies
`4 zᵀLz = xᵀL³x −54 xᵀL²x +729 C`.
Adding a constant to z does not change that energy. For the integer coordinates just given, twice the weighted edge sum Σ_{ij∈edges} z_i z_j is therefore exactly Σ_i deg(i)z_i² minus this prescribed energy.

To upper bound the doubled edge sum, count each vertex's incidences to highs and lows separately. In each target side keep only positive products z_i z_j and select the largest ones up to the corresponding degree capacity, never reusing a target vertex and excluding the source itself. Sum over the sources. This relaxes both consistency across endpoints and all nonpositive edge contributions, so is an upper bound. For each of the thirteen lattice survivors its required doubled edge sum exceeds this bound; the replay prints both exact sides for every survivor. Therefore C=1986 is impossible and, by evenness, C≤1984. This does not settle the last order-294 spectrum.
