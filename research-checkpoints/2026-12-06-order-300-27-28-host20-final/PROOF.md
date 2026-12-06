# Closing the 136- and 192-high degree-27/28 spectra at order 300

The [exceptional census and exclusions](../2026-12-06-order-300-27-28-exceptional/PROOF.md) leave only ordinary high components. The [ordinary screen](../2026-12-06-order-300-27-28-ordinary-reduction/PROOF.md) makes them line graphs of simple bipartite bases, with host degrees 14 through 20 and port degrees at most five. No component has attachments.

## Host degree 20 is impossible

Put \(Q=30I-L\) and \(P=Q^2-10Q-2J\), which is 336 times the least-positive Laplacian eigenspace projector. Choose vectors with Gram matrix \(P\); the high norms squared are ten. Suppose a base host has degree 20. Its twenty incident edges give a clique of twenty high vertices. Any pair shares the other eighteen highs in that clique. The high-edge codegree cap is eighteen, so the pair has no common low neighbor and its projector inner product is \(18-8=10\). Thus all twenty projector vectors equal one vector \(p\), and their low-neighbor sets are pairwise disjoint.

For a high \(x\) in this clique, the eigenvector equation \(LP=6P\) implies that the sum of \(p\)-pairings over all its neighbors is \((28-6)\|p\|^2=220\). The nineteen clique neighbors contribute 190. Its other high neighbors are edges incident at its port; if that port has degree \(A\), a pair consisting of \(x\) and such a neighbor shares exactly \(A-2\) high neighbors, since the simple base is bipartite. It shares at most \(k=30-20-A=10-A\) low neighbors, so its total codegree is at most eight and its projector pairing is nonpositive. Therefore the low neighbors of \(x\) contribute at least 30. The port has even degree by parity of \(k\) and has at least two incident edges (a degree-one port would give \(k=9\), impossible). Thus \(k\le8\).

Across all twenty clique members this gives sum at least 600 on at most 160 **distinct** lows. Their squared pairings with \(p\) sum to at least \(600^2/160=2250\) by Cauchy–Schwarz. The twenty clique vertices themselves contribute \(20\cdot10^2=2000\). But \(P^2=336P\), so the squared pairings over all vertices sum to \(336\|p\|^2=3360\), less than 4250. This excludes every host of degree 20.

## Positive inertia

Every base edge touches exactly one host of degree at most 19; also every host has degree at least 14. With 136 or 192 highs, at least eight or eleven hosts, respectively, are needed. The host incidence rows have disjoint supports and squared norms equal to their host degrees. As in the [positive-subspace proof for order 294](../2026-12-06-order-294-final-spectrum-inertia/PROOF.md), their transposed images yield one independent positive direction of \(Q[H]-10I\) per host. For example, if \(U\) is the host incidence submatrix and \(M=UU^{\mathsf T}\), then \(M\) is diagonal with entries above ten and, for nonzero \(z\), \(z^{\mathsf T}(M^2-10M)z>0\); nonhost incidence rows only add a nonnegative term.

The full \(Q\) has only seven eigenvalues above ten in the 136-high row (30 once, 24 six times), and only eight in the 192-high row (30 once, 24 seven times). Extending the high vectors by zero contradicts these positive indices in both cases. Thus both spectra are impossible. The 80-high row is not decided by these bounds.
