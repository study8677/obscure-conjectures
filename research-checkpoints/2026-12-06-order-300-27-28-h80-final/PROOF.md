# Closing the 80-high degree-27/28 spectrum

The [exceptional census](../2026-12-06-order-300-27-28-exceptional/PROOF.md) leaves only ordinary high components. The [ordinary screen](../2026-12-06-order-300-27-28-ordinary-reduction/PROOF.md) gives simple bipartite bases with host degrees 14 through 20 and port degrees at most five; each high corresponds to a base edge, touching exactly one host. [The degree-20 exclusion](../2026-12-06-order-300-27-28-host20-final/PROOF.md) applies equally here. Thus 80 highs require exactly five hosts, by \(14t\le80\le19t\).

For every base edge its endpoint degree sum is even, so every port only meets hosts of its own parity. The number of odd hosts is even, by summing the host degrees to 80. It cannot be four, since the single even host could not meet any even port of positive degree (every such port has at least two distinct hosts). Thus there are zero or two odd hosts, and each odd port has degree one. In particular an odd host gives a pure clique in the high graph. For even hosts the surviving port degrees are two and four.

## Excluding hosts of degree 16, 17 and 18

In the positive-incidence realization of a connected ordinary high component, a low's projection has coordinates whose pairings along each base edge are the sum of the host and port coordinates. Negate the port coordinates, so binary pairings become differences of the new coordinates. Connectivity makes the coordinates integral after subtracting a common scalar. The projection is the minimum-norm coordinate assignment with these differences, so its squared norm is the sum of squared deviations of these integral labels from their mean.

A component containing a host of degree at least 16 has at least \(d=17\) axes (that host and at least 16 ports). If no label occurs \(d-3\) or more times, the number of unordered unequal pairs is at least \(4(d-4)\): a largest class of size \(m\ge d/2\) gives \(m(d-m)\ge 4(d-4)\), while if \(m<d/2\), the sum of squares of class sizes is at most \(md<d^2/2\), so unequal pairs exceed \(d^2/4\). The variance identity then gives squared norm at least \(4(d-4)/d>3\), impossible. Shift the most common label to zero. At most three labels are nonzero; their absolute values are at most one, since any squared label at least four would give variance at least \(4(1-3/d)>3\) by Cauchy–Schwarz. The low-vector norm squared is three.

Consider a low meeting a mark at a host of degree \(D\in\{16,17,18\}\). Its host and port labels must be either \((1,0)\) or \((0,-1)\). Mixed edge codegree cap 13 limits it to thirteen other highs at the host. With host label 1, at most two host edges can be canceled by positive port labels. This leaves at least \(D-3\) other highs at the host, too many for \(D=17,18\). For \(D=16\), two distinct ports must both cancel. They are even ports of degree at least two, so each touches a further host whose label must be positive as well (an edge difference is either zero or one). This needs at least four nonzero labels: the marked host, the two ports and a further host. It is impossible.

Thus the selected mark must have labels \((0,-1)\). At most two other high neighbors at its host can then be selected (each needs a distinct additional negative port label), and at most \(A-1\) at its port of degree \(A\). The number of one-low triangles through the high mark is at most \((A+1)k\) for \(k=30-D-A\). Its lower bound from the marked triangle equations is \(444-14k-2[\binom{D-1}{2}+\binom{A-1}{2}]\). The replay compares them for \((D,A)=(16,2),(16,4),(17,1),(18,2),(18,4)\); the lower bound strictly exceeds the upper in every case.

## Excluding the remaining degree-19 host

If a degree-19 host occurs, it has only leaves on the port side, hence gives a high clique K19. Each high in this clique has ten low neighbors. Put \(P=Q^2-10Q-2J\) as in the [degree-20 argument](../2026-12-06-order-300-27-28-host20-final/PROOF.md), and use its Gram vectors. Every high has norm squared ten. The P pairing of two different clique highs is nine or ten: there are seventeen common highs and at most one common low. Pairing ten means their vectors coincide. Different vector types have pairing nine and do not share a low; two clique vertices of the same type share exactly one low. Each low that meets this clique therefore meets only one vector type. It meets at most three clique highs: if it meets \(r>0\), the mixed codegree cap implies \(r-1\le13\), and its squared projection to the clique's \(Q\)-span is \(r-r^2/20\), which exceeds three for \(4\le r\le14\).

Let the multiplicities of the P-vector types in the K19 be a partition of 19. For a type of size \(s\), group the lows selecting that type and write \(r_y\) for the number of its highs selected by \(y\). Then
\[
 \sum_y r_y=10s,\qquad \sum_y \binom{r_y}{2}=\binom{s}{2},\qquad
 \sum_y r_y^2=s(s+9).
\]
The groups are disjoint. Fix a high vector \(p\) of type \(i\) with size \(m\). For a high of a type of size \(s\), the clique contribution to its own neighbor inner-product sum is \(161+s\); the full sum is 220 by \(LP=6P\), so the mixed contribution is \(59-s\). For lows in type \(i\)'s group this gives the weighted sum \(\sum r_y\langle p,y\rangle=m(59-m)\), with \(y\) denoting the projector vector of the low. In a different type's group the weighted sum is at least \(s(39-s)\): two distinct clique vectors have squared difference two, hence their integer pairings with a low of squared norm four differ by at most two. Denote these lower bounds by \(W\). By Cauchy–Schwarz each group's squared pairings contribute at least \(W^2/[s(s+9)]\).

For the unweighted sum in a group, use
\[
 3\sum_y \langle p,y\rangle
 =\sum_y r_y\langle p,y\rangle+\sum_y(3-r_y)\langle p,y\rangle.
\]
When a low does not select a high of type \(i\) in the clique, its pairing with that high is at least \(r_y-2\) by the nonedge formula and the \(r_y\) known common highs. This includes every other type's group and the own group whenever \(r_y<m\). For an own-type low selecting all \(m\) highs, the pairing is at least \(\max(-7,5-m)\): the mixed-edge formula gives \(-7\), and the remaining mixed deficit at its marked high is \(41+m\), of which the other nine low neighbors consume at least 36. The script enumerates exactly the possible counts of \(r_y=1,2,3\) satisfying the displayed two counts, allowing the weakest resulting lower bound on the unweighted sum.

Within the clique, the sum of \(p\)-pairings is \(171+m\), and their squared sum is \(1539+19m\). All \(P\)-pairings are integers and sum to zero over the graph. Thus the other vertices, outside the clique and all its incident low groups, contribute squared sum at least the positive part of the lower bound on the known unweighted sum (by \(x^2\ge |x|\) for integers). The exact replay evaluates the resulting combined lower bound for every test type in each of the 490 partitions. In every partition at least one type exceeds \(336\|p\|^2=3360\), contradicting \(P^2=336P\). This excludes a pure K19 high clique.

All five hosts now have degree at most 15, so they cannot supply 80 highs. The 80-high row is impossible. Together with the preceding three exclusions, no degree-27/28 spectrum remains at order 300.
