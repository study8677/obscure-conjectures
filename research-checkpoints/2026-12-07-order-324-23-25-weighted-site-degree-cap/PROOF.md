# Neighbors of a low cannot contain eleven mutually adjacent highs

Work in the [order-324 degree-23/25 model](../2026-12-07-order-324-23-25-largest-host-screen/PROOF.md). The Gram vectors have squared norms four for lows and two for highs, and inner product one on edges and zero otherwise. The low vertex has degree 23; if it has h high neighbors, it belongs to 43+h triangles.

Suppose eleven of its high neighbors form a clique. Let u be the sum of their vectors, v the sum of all twelve remaining neighbor vectors, and l the low vector. Then u²=132, l·u=11, l·v=12 and u·v=x≥0. There are 55 edges within the clique, so the number of edges among the twelve remaining neighbors is 43+h−55−x=h−12−x. Their vectors' individual squared norms total 2(h−11)+4(23−h)=70−2h. Therefore v²=46−2x. With c=1/12 and d=6/23,
$$
 |l-cu-dv|^2=4-\frac{11}{12}-\frac{144}{46}+2d(c-d)x
 le -\frac{13}{276}<0.
$$
This is impossible.

## Consequence for bipartite sites of sufficiently large degree

Let an ordinary bipartite host have at least 20 sites. Its sparse gauges have at most L marks per low, with L=5 for sizes 20–25 and L=4 for sizes at least 26. Any site of degree D≥L+10 cannot be negative: that would require all D neighbors positive. It also cannot be positive: at worst L−1 adjacent edges are suppressed by negative marks, leaving at least eleven high neighbors from a single host clique. Thus it is unmarked by every low, so its ordinary degree equals its weighted level.

In addition, every site has degree at most 17. If D≥18, the site is unmarked and each of its neighbors is safe, since a negative mark on a neighbor would require a positive mark on the original site. Two such safe sites give the opposite weighted level at least nine, and the two levels sum to 27, so D≤18. In the equality case pick ten safe neighbors of the degree-18 site. The [safe-block triangle inequality](../2026-12-07-order-324-23-25-largest-host-screen/PROOF.md#safe-level-nine-groups) yields 10+1+18≤28, a contradiction. This argument is valid on any such host, irrespective of side sizes.

Consequently for a side of weighted level k, either a site's degree is below the threshold L+10 or it equals k and is at most 17. This bounds the maximum degree on each side and hence the edge count. The checker applies that edge-count test at smaller-side sizes 4 through 12, after the earlier mode cap. At size three, it instead uses the [exact seven-mask history](../2026-12-07-order-324-23-25-three-side-exact-modes/PROOF.md), with cap 17 and requiring all small-side degrees at or above the threshold to equal k. Opposite degrees are at most three, so they need no additional restriction. The resulting bitmask records the mode together with the forced value of k, or records that no value was forced. Both earlier independent inertia computations still must agree for every checked matrix.
