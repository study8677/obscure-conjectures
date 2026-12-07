# Simultaneous side-contrast rank excludes every larger-side-25 host

The [previous checkpoints](../2026-12-07-order-324-42-43-two-distance-cut/PROOF.md) leave \(k=14\), at most two marks per low, and \((s,N)=(23,115),(25,119),(25,121),(25,123),(25,125)\). In all five the host degrees are odd. The missing-edge graph inside \(K_{5,s}\) therefore has every degree even, with respectively \(0,6,4,2,0\) edges. Any nonempty finite simple graph with all even degrees decomposes into cycles. In this bipartite graph each cycle has length at least four. With two edges nothing is possible, with four only one 4-cycle is possible, and with six only one 6-cycle is possible. Up to site permutation, their missing X-neighborhoods are \(\{0,1\},\{0,1\}\) and \(\{0,1\},\{1,2\},\{0,2\}\), respectively. Each host site has degree at least three. A negative low mark would need at least three positive opposite marks, so all gauges are positive.

Let \(m\) be the number of X co-mark cliques. The [five-side screen](../2026-12-07-order-324-42-43-side-five-gauge-screen/PROOF.md) proves they partition X, \(m\le6\), clique size \(c\le10\), and \(q_{Cy}\), the base adjacency plus XY co-mark count at any site in clique \(C\) to \(y\), is constant over that clique. The number of XY lows from \(C\) to \(y\) is \(c q_{Cy}-b_{Cy}\), where \(b_{Cy}\) is the number of host edges from that clique to \(y\). The number of singleton lows on \(C\) is \(c(15-c-\sum_y q_{Cy})\). At site \(y\), the total lows marking it is \(31-\deg(y)\). Counts must be nonnegative; the number of all singleton lows is at most \(47+2N-14(s-5)\).

No YY pair can be co-marked twice. As in the [two-X projection test](../2026-12-07-order-324-42-43-two-distance-cut/PROOF.md), repeated marks would give a residual pair of norm squared \(1+q\) and dot \(-1+q\), where \(q=4/(s+5)\). The charge of each is now the negative of the two-X charge \(c=1-10/(s+5)\). The half-sum has norm squared \(q\), charge \(-c\), and exhausts \(c^2/q\) common squared norm. If that cost is affordable, its use leaves only \(1/5\). An outside high has nonnegative dot with the half-sum (the average of two full bits), so its residual charge after projection is at least one, while its residual squared norm is at most two. This violates Cauchy. YY co-marks therefore form a simple graph on five sites.

## Rank and exact pruning

The X and Y contrast spaces are orthogonal to \(P\), so the compression of \(F-13I\) to their sum is positive semidefinite of rank at most five. On X its quadratic form is the sum of the squares of the clique sums of a contrast. Consequently its image can be identified isometrically with the vectors in \(\mathbb R^m\) with coordinate sum zero. On Y its form is \(18I+A_Y\) on the sum-zero subspace, where \(A_Y\) is the simple YY co-mark adjacency. The cross form is given by \(Q=(q_{Cy})\) on the respective contrast spaces.

Write \(H\) for the matrix \(Q\) with its row and column means removed and grand mean added. The Y Gram after projecting off the X-contrast image is the Y form minus \(H^\mathsf TH\) on the Y contrast space. It must be positive semidefinite with rank at most \(6-m\). In particular its kernel has dimension at least \(m-2\). The Y form is at least \(14I\) on Y contrasts (the YY graph has maximum degree at most four). Therefore \(\|H\|_F^2\ge14(m-2)\). For any \(y,z\), the sum of squared mean-centered values of \(q_{Cy}-q_{Cz}\) over the cliques is at most 36, the maximum Y squared contrast norm. The partial mean-centered sum never decreases when another coordinate is added. For \(m=6\) the Y residual rank must be zero, so all full pair values equal the corresponding Y squared contrast norms, each 34 or 36. These exact necessary bounds prune the search. Centering is an orthogonal projection, so an upper bound for the attainable squared norm before full assignment is the current uncentered squared norm of \(Q-J\) plus the remaining cliques' separately maximized contributions, with \(J\) the all-ones matrix.

More explicitly, in the Y basis \(e_i-e_4\), \(0\le i<4\), the Gram is
\[
18(\delta_{ij}+1)+(A_Y)_{ij}-(A_Y)_{i4}-(A_Y)_{4j}.
\]
Put \(z_{Ci}=q_{Ci}-q_{C4}\). The projection Gram is
\[
\sum_C z_{Ci}z_{Cj}-\frac1m\Bigl(\sum_Cz_{Ci}\Bigr)\Bigl(\sum_Cz_{Cj}\Bigr).
\]
The code multiplies the difference by \(m\) and uses exact fraction-free elimination to test PSD and rank at most \(6-m\). A zero pivot requires all remaining entries in that column zero. All operations are integral, and intermediate products use a wider integer type with checked division and narrowing.

## Finite coverage

Enumerate every clique-size partition of \(s\) into at most six parts of size at most ten. Allocate the deficient X vertices to those cliques, ignoring only permutations of equal-size cliques. For each allocation enumerate \(q_{Cy}\) with the exact nonnegative XY count and available Y marks, and check the singleton count on C. Y columns with identical host-deficiency data and identical previously chosen \(q\) are interchangeable, so their next \(q\) values may be sorted. At a completed allocation enumerate all simple YY graphs and check that each remaining Y mark can be a singleton within the remaining budget. Test the scaled residual Gram on each surviving graph. These are necessary conditions only, so the absence of any accepted allocation excludes the host.

There are no accepted allocations for \(N=119,121,125\) at \(s=25\). These cases together with the parity obstruction for \(N=123\) exclude every larger-side-25 case. The \(K_{5,23}\) case remains.
