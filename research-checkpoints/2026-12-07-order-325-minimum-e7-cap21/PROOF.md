# Minimum-cost E7 components at order 325 have at most 21 highs

Use the [exceptional dual-lattice setup](../2026-12-07-exceptional-component-dual-cost/PROOF.md). In a rank-seven E7 high component at minimum cost (3/2), the projection P of the common vector to its span is an E7 dual weight of squared norm (3/2). The minimum-cost weights form one Weyl orbit, and their unit-dot sections each contain 27 roots, as in the [earlier section verification](../2026-12-07-order-324-31-34-odd-component-efficiency/PROOF.md). The script regenerates the roots by simple reflections, checks the orbit and computes one representative unit-dot section (R=(r_1,ldots,r_{27})). The Gram matrix G of the section satisfies
[
G{f1}=18{f1},qquad G^2=6G+8J,
]
by exact multiplication. Hence the positive spectrum of the full section is 18 (only on the constant direction) and 6. Its frame on the root span is 18 on P and 6 on the perpendicular directions: the section spans rank seven, and its vector sum is 18P as both sides of that equality have dot 18 with every section root.

Suppose at least 22 of the section roots occur as graph highs. Let S be that retained set. It spans rank seven: for a root subset with Gram G_S, the entrywise square equals (G_S+2I) because the distinct dot entries here are zero or one and the diagonal is two. This has rank (|S|), and also is the Gram matrix of rank-one symmetric tensors in the root span. In rank at most six its rank would be at most 21. Thus the retained and full spans agree.

Every graph low has squared norm three in the two order-325 rows, so its projection y to the component span has squared norm at most three. It pairs to a bit with every retained root. The replay classifies all possible y for any retained set of at least 22 roots, as follows. It verifies a fixed family of 29 independent seven-root bases covering all five-root erasures: for every set of five omitted roots at least one basis is disjoint from it. The same is true with fewer omissions by enlarging the omission set. On a contained basis the seven inner products with y are bits, which determine y uniquely. Enumerate all 128 patterns for each basis using the rational inverse Gram, rejecting squared norm above three or more than five non-bit entries on the full section. The exact resulting full evaluation vectors are those of
[
  0,qquad P,qquad r_i,qquad P-r_iquad(1≤i≤27).
]
These are identified by their full dot vectors (zero, ones, rows of G, and their complements). The check proves a necessary list independent of any parity condition.

The full dot vector of (r_i) has a non-bit 2 at i, and that of (P-r_i) has a non-bit −1 at i. Thus for the retained set S, every low projection lies in the span of P and the at most five omitted roots. Choose a nonzero y perpendicular to this span inside the seven-dimensional section space, possible since the span has dimension at most six. Then y is perpendicular to every low vector and to all highs outside the component by orthogonality of high-component spans. Within the retained component its frame quadratic form is at most that of the whole section (each omitted rank-one term is PSD); this latter form on y is (6|y|^2) since y is perpendicular to P.

However, y lies in the full graph Gram span, and the full positive frame is bounded below by (9I) in both 325 rows. Its quadratic form is at least (9|y|^2), contradicting the upper bound. This proves the rank-seven minimum-cost exceptional cap of 21 highs in each row. It is not a full spectral-row exclusion.
