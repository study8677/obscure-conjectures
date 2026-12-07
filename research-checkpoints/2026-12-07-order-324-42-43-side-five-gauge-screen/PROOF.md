# Five-side host: mark and clique restrictions

Use the order-324 degree-42/43 model (136 lows, 188 highs), the [five-side reduction](../2026-12-07-order-324-42-43-host-side-exactly-five/PROOF.md), and the [sparse gauge](../2026-12-07-order-324-42-43-sparse-low-cuts/PROOF.md). The host has sides X,Y of sizes s,5, order v=s+5, and N edges. A low has a signed integer gauge z with at most three unit marks. Write A,B for its signed sums on the two sides, S=A−B; the high-span projection is z−(S/v)σ with σ=+1 on X and −1 on Y. A negative mark at a host site requires a positive mark at every opposite base neighbor. The base degrees have common parity. The frame eigenvalues are 45 once, 36 five times, and 13 forty-three times. The top vector P has squared norm 36/5 and inner product one with every full vector. The [earlier host budget](../2026-12-07-order-324-42-43-host-side-four-or-five/PROOF.md) leaves 102 host triples, of which 83 permit an additional ambient dimension. All have s≥23.

## A three-mark low exists

The enlargement in the [six-side analysis](../2026-12-07-order-324-42-43-six-side-two-marks/PROOF.md) applies since v≥28. In the enlarged space of dimension v, host edges are incidence vectors, outside highs project to zero, and all lows project to their exact signed gauges. The three-mark equation restricts the projected coordinates ξ,1−ξ of P to ξ∈{0,1/3,2/3,1}. The norm bound sξ²+5(1−ξ)²≤36/5 excludes 2/3 and 1. The integral-charge argument in the six-side analysis excludes 0 (the residual squared norm would be 36/5−5, strictly between zero and 36/5). Thus ξ=1/3.

Write D=36/5−(s+20)/9 for the residual squared norm, and M for the number of negative low marks. Summing the coordinates of 45P on X and Y and removing the host edges gives signed low mark totals 15s−N and 150−N. The actual mark count adds 2M. Each low's residual squared norm is three minus its mark count, while outside highs contribute twice their number. The residual frame trace is therefore 634−15s−2M. Its lower bound is 13(49−v)+32D/(36/5), from the frame floor 13 and the top direction's extra 32. Thus
\[
2s+85+(40/9)D+2M\le147.
\]
Only (s,N)=(23,115),(25,121),(25,123),(25,125) survive. The trace gives M≤2 in the first and M≤1 in the other three. In the first the base is complete, so a negative mark is in fact impossible.

## Every low has at most two marks

The weighted site degrees are k on X and 45−k on Y. The signed total of all marks is k(s−5)+225−2N, at most 272. Write d=5s−N for the total edge deficit. There are at most floor(d/4) X leaves if all degrees are odd, and none otherwise. Non-leaf X sites cannot be marked negatively. The Rayleigh quotient on a unit contrast of two non-leaf X sites is k minus their co-mark count; hence k≥13. For k=13 no two non-leaf sites of X co-occur. Each non-leaf X site needs at least k−5 marks, so if more than 136 such marks are needed this is impossible. The arithmetic cuts leave ten tuples, all but one with k=14.

For k=14 all these tuples have odd degrees, d≤6 and N>4s+1, so Y has no leaf. Put J=47+2N−14(s−5). The unused mark capacity is at most J, and 2M≤J; hence there are at most J singletons, and a negative mark requires an X leaf and J≥2.

### Positive-mark branch for k=14

Let C be the X co-mark count matrix with zero diagonal. On X contrasts the frame is the compression of 14I+C, since the signed gauge correction is orthogonal to every contrast. The frame floor implies Cᵢⱼ≤1. If Cᵢⱼ=1 the contrast eᵢ−eⱼ is an eigenvector at 13, so the difference of those rows of I+C is constant on X and vanishes at i,j. Such rows are identical; the co-mark graph is a disjoint union of cliques. The contrast space is orthogonal to P (its projection has a constant coordinate on X). Only the five 36-directions contribute to the positive rank of the compression of F−13I. For a union of cliques that rank is the number of cliques minus one, so there are at most six. At most d/2≤3 X sites have degree below five. Any clique of size greater than ten would contain a degree-five site with only nine marks but at least ten clique neighbors. Thus all clique sizes are at most ten.

For each x∈X and y∈Y, let q_y be the base adjacency bit plus their XY co-mark count. These values are constant over x in one clique. Indeed apply the 13-eigenvector equation for eᵢ−eⱼ in the clique against the projection of e_y: the difference in q_y is canceled by a correction with numerator the difference of sums of S over gauges marking i and j. Those sums lie in [0,26], since the gauges are positive, a gauge marking X has 0≤S≤2, and a site has at most 13 marks. Their difference has magnitude less than v, so this integer over v and the integer difference in q_y must both vanish.

The X mark total is 9s+d. Beyond XX co-marks, the number of X marks used as XY marks or singletons is Σ c(10−c)+d, for clique sizes c. Y has 5(31−s)+d marks total and at most J singletons are available globally, giving Σ c(10−c)≤J+5(31−s).

For a second bound, distribute the even Y deficits d_y=s−deg(y), with sum d. When c>d, every y has some base neighbor in the clique and so q_y≥1. The clique contributes at least c(q_y−1) XY marks to y, whose total mark capacity is 31−s+d_y. Hence q_y−1≤floor((31−s+d_y)/c). Each vertex of the clique requires 15−c−Σ_y q_y singletons after accounting for XX and XY co-marks, as the base degree cancels. The sum of the resulting nonnegative lower bounds on singleton counts over c>d cannot exceed J.

The verifier exhausts the integer partitions and even deficit distributions. For (s,N)=(27,131),(27,133),(27,135),(29,145), none survive; a negative mark is impossible in each of these four cases. This leaves six tuples in the at-most-two-mark branch. The complete row is not excluded.
