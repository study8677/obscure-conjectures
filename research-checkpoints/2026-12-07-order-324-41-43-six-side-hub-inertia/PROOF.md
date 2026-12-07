# Signless-Laplacian hub inertia excludes the last level-eleven cases

Use the [four-mark branch reduction](../2026-12-07-order-324-41-43-six-side-four-mark-branches/PROOF.md). The remaining profiles specify a bipartite host B with side sizes \(s,6\), \(N\) edges, ordinary weighted level \(k\) on the large side, and common degree parity. The nonzero eigenvalues of the host's shifted line adjacency equal those of the signless Laplacian \(Q_B\), by the ordinary edge incidence matrix. Write \(p\) for the allowed number of eigenvalues above nine.

On the six-site side enumerate the parity-admissible positive degrees \(d_y\le\min(s,36,45-k)\) with sum \(N\). The last cap holds because a site of degree above \(45-k\) would certainly be safe and then its weighted degree must be at least its host degree. Call the sites of degree at least ten hubs. In \(Q_B-9I\) the hub coordinate block is diagonal positive, so there are at most \(p\) hubs. If there are exactly \(p\), their Schur complement is negative semidefinite. A remaining site \(y\) cannot have degree nine: its Schur diagonal would be zero (there are no edges between sites on that side), yet its row still has a nonzero incidence to an X neighbor.

Let \(h=p\) be the number of hubs, \(H_j\) their degrees and \(\Delta=hs-\sum H_j\) the number of missing hub–X incidences. For a nonhub \(y\) of degree \(d<9\), take the indicator of its X neighbors as the X test vector in the Schur complement. On the Y complement set every coordinate except that of \(y\) to zero. The X contribution is bounded below by the negative of
\[
\sum_{i\sim y}(9-d_i)+\sum_j\frac{|N(y)\cap N(j)|^2}{H_j-9}.
\]
To bound the first sum let \(d_0\) be the least integer of the common degree parity at least \(h+1\). If a neighbor of \(y\) misses \(\ell\) hubs, its degree is at least \(d_0-2\ell\); it has \(h-\ell\) hub neighbors and the additional neighbor \(y\). Thus the displayed sum is at most \((9-d_0)d+2\min(\Delta,hd)+d^2\sum_j 1/(H_j-9)\). The other terms of the quadratic form are \(2d z-(9-d)z^2\), where \(z\) is the coordinate of \(y\); maximize over \(z\) to get a necessary inequality:
\[
d^2\le(9-d)\left[(9-d_0)d+2\min(\Delta,hd)+d^2\sum_j(H_j-9)^{-1}\right].
\]
The verifier applies only this necessary inequality, except for the additional specific witness below. If the number of hubs is below \(p\), it does not assume a negative semidefinite complement.

For the three level-eleven cases \(s=22,p=4\) and \(N=100,102,104\), all degrees are even. At least four hubs are necessary because three would give at most \(3\cdot22+3\cdot8=90\) edges; hence there are exactly four. All hub degrees are at least 18 and \(\Delta\le4\). For a nonhub of degree eight the bracket in the inequality is at most \(24+8+64(4/9)<64\), a contradiction. Thus both nonhubs have degree at most six, and \(N\le100\). Equality forces their degrees both six and the four hubs universal. Every X neighbor of one nonhub then has at least five neighbors and even degree, so it neighbors both nonhubs. The two nonhubs share six X neighbors.

For that last host, in the Schur complement set the two nonhub coordinates to one, the six shared X coordinates to \(1/2\) and the other sixteen X coordinates to \(-1/10\). The quadratic value is
\[
-18/4-80/100+12-6-(4/13)(6/2-16/10)^2=63/650>0 .
\]
This contradicts the exhausted positive-mode budget. It is a fifth positive direction after the four hub coordinates, so the last level-eleven case is impossible. The verifier exhausts the six-site degree sequences under these same necessary cuts for all 1,008 prior profiles and excludes another 72 level-ten profiles. It leaves 933 necessary level-ten profiles, not a complete exclusion of the family.
