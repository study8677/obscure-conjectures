# Smaller side at most ten in a large ordinary bipartite base

Use the degree-41/43 row's 84-dimensional positive space, normalized cost budget 36/5, and budget of six eigenvalues above 9. Consider any large ordinary bipartite base with sides s≥t, 26≤v=s+t≤85, edge count N and p modes above 9. Its cost is st/v. By the [site degree cap](../2026-12-07-order-324-41-43-large-base-degree-cap/PROOF.md), every base degree is at most 36. For any nonempty outside high component its cost is at least 1/2 (use m/(m+1) from its possible maximum degree m−1). The total outside vertices 172−N cost at least (172−N)/45; if p=6, replace 45 by 9 since no outside component then has a mode above 9.

Suppose t≥10. The host cost C=st/v is at least t/2≥5. If p=0, N≤9C by the Gram-sum inequality. So the full cost is at least C+(172−9C)/45≥172/45+4>36/5, impossible. Hence 1≤p≤6.

On either side at most p sites can have degree above 9, from the diagonal restriction of the base signless Laplacian minus 9I. If there are exactly p, every other site on that side has degree at most eight, by the [zero Schur-diagonal obstruction](../2026-12-07-order-324-41-43-large-nonstar-base/PROOF.md). Thus for k≤p such sites, use opposing side size capped at 36 for each of them and the opposing side size capped at nine or eight for the rest (eight only when k=p). Take the maximum over k on each side and the minimum of its two caps.

We also compare with the complete bipartite base. On the alternating vector's orthogonal complement its signless Laplacian has eigenvalues t (s−1 times), s (t−1 times) and v (once). Both the actual and complete Laplacians vanish on the alternating direction. On the (v−1−p)-dimensional subspace of the complement with actual eigenvalues at most 9, the trace of the complete signless Laplacian is at least the sum of its v−1−p least positive eigenvalues. This trace comparison follows by expanding the orthogonal projection weights on a complete eigenbasis: they belong to [0,1] and sum to v−1−p. Since t≥10>p≥1 the sum is (s−1)t+(t−p)s. Subtracting the actual trace on that subspace gives the lower bound
`(s−1)(t−9)+(t−p)(s−9)`
on the trace of the missing-edge signless Laplacian, which is positive semidefinite. Its total trace is 2(st−N). This gives another exact edge-count cap.

Apply the caps, the connectivity lower bound v−1, and the outside cost lower bounds to all s,t,p,N. The exact table retains only (s,t,p,N)=(24,10,6,172) and (25,10,6,172). Thus no t≥11 survives. This is a necessary bound rather than an exclusion of the two size-ten shapes.
