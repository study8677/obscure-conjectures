# The final order-245 spectrum

The [arithmetic roster](../2026-12-06-orders-241-245-screens/PROOF.md), [five Gram exclusions](../2026-12-06-order-245-five-exclusions/PROOF.md), and [39/40 cut exclusion](../2026-12-06-order-245-degree-39-40/PROOF.md) leave the row of degrees 38/40, roots 2,35,42, multiplicities 4,84,156, and 95 highs.

The [marked-high formulas](../2026-12-06-order-243-seventeen-cut-exclusions/PROOF.md) give, for each high with k low neighbors: k≤16; a least-root drop budget of 48 with at least three per mixed edge; mixed codegree cap W=28 and high edge/nonedge codegree caps 33/30; and exactly 636−k triangles through the high. More precisely a mixed edge of codegree w spends 3+(28−w), so the sum of the deficits 28−w is at most 48−3k. Each high has induced high degree at least 24. This excludes E6/E7; E8 is excluded by the same integral-center argument since 95>36. Thus the high representation in the 42I−L Gram is by generalized line components.

## Attachments

Suppose an attached high x and its opposite tip x' have vectors e_i+f and e_i−f, with f a private unit coordinate. The same q=40−k highs are adjacent to both: they are all the other roots at the host i. They come in s singleton roots and p opposite pairs, with q=s+2p. The high common-neighbor cap 30 forces q≤30. Write F for the number of common low neighbors of x,x'. Then F≤30−q, and among the k low neighbors of x there are j=k−F≥10 incident to x but not x'.

Every such single low has product 1/2 with e_i. Within the host system, after projecting off x,x', each singleton gives a remaining dot product of ±1/2 in a mutually orthogonal unit direction. Each pair gives the same cost from its unit auxiliary direction: since its two vectors sum to 2e_i, precisely one of the two is selected. The squared cost including the projection onto x,x' is at least 1/2+(s+p)/4. The low norm square is four, so q+s≤28. Additionally a single low selects at most R=p+s of the q common highs. A double low (incident to both x,x') has product one with e_i and therefore selects both members of every opposite pair, at least 2p common highs.

For a single low, let δ=28−w be its deficit with x. Among the k marked low neighbors it is adjacent to at least 28−δ−R others, so the sum of missing low incidences from singles is at most j(k−1−28+R)+(48−3k). For a double low the number of adjacent marked lows is at most 28−2p. Comparing the lower and upper cross counts between the singles and doubles, and testing the total deficit from singles alone, yields the first screens in the attachment replay.

In the remaining cases there are at most C(q,2)−p all-high triangles through x because the p opposite pairs are nonedges. There are at most jR+Fq one-low triangles. If M1 and M2 count one-low and two-low triangles through x, then M1+2M2≤28k by the mixed codegree cap. Thus the total triangle upper bound is C(q,2)−p + floor((jR+Fq+28k)/2), strictly below 636−k in every remaining ledger row. Attachments are impossible throughout the high graph.

## Pure ordinary hosts

We may now assume all host cliques are pure. For a mark in the line graph of an ordinary base edge with endpoint weights A≤B, A+B=42−k. Apply the usual pure-host bounds from the [mixed-cut proof](../2026-12-06-order-243-seventeen-cut-exclusions/PROOF.md): caps on the weights, all-high triangles, the small host deficit, and the bound on one-low triangles supplied by each clique. This excludes all modes except (k,A,B)=(14,1,27),(15,1,26),(16,1,25).

In these three cases, the marked high lies in a pure B-clique. A low neighbor selecting r of that clique has projection norm square r−r²/(B+1)≤4. Since it sees at most (r−1)+(k−1) common neighbors on its mixed edge with the mark, its individual deficit cannot exceed 48−3k, so necessarily r≥24,23,22 in the three cases respectively. Hence the mark sees at least k(r−1) one-low triangles. Each high-high edge at the mark already has B−2 common highs and total codegree at most 33, giving a combined capacity of (B−1)(33−(B−2)). These two bounds contradict each other in all three cases.

This finishes order 245. Combined with the [246–248 exclusions](../2026-12-06-orders-246-248-final-exclusions/PROOF.md) and the [empty roster at 249](../2026-12-06-orders-246-250-screens/PROOF.md), the lower bound for a possible graph in [§8 Question 2](https://arxiv.org/html/2611.21670v1#S8) is 250 vertices. The existence question remains open.
