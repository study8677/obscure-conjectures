# The intermediate AWGN problem for ten codewords in seven dimensions

**Scope.** In the notation of Nikola Zlatanov,
[arXiv:2608.25805v1](https://arxiv.org/html/2608.25805v1), this proves the
specific instance ((M,n,k)=(10,7,3)) of Conjecture 1:
(K^*_{10,7}=24). It does not resolve the conjecture for every (n,k).
The geometric bound in both directions is verified in Lean. The receiver
corollary invokes the source's established Eq. (34), not a new Lean
formalization of a Gaussian-channel probability model.

## Exact statement

For a tuple of ten unit vectors (X=(x_0,ldots,x_9)) in (mathbb R^7)
and a positive real scale (s), put
[
E_s(X)=\sum_{i\ne j}\exp(s\langle x_i,x_j\rangle).
]
The sum is ordered. For every (epsilon>0), there is (S>0) such that for
every real (s\ge S), every unit tuple satisfies (E_s(X)\ge24-\epsilon)
and there is a unit tuple with (E_s(X)\le24+\epsilon). In particular the
minimum tends to 24. The formal theorem is
`AwgnCompletion.seven_dimensional_variational_squeeze` in
`AWGNSevenDimensionalPublicTheorem.lean`. Its hypotheses do not presume
a minimum, an upper energy cap, or a property of a channel.

The paper packs at optimal maximum pair correlation zero in this
orthoplex regime. This is also verified by
`paper_orthoplex_packing_zero` and `paper_orthoplex_packing_unique`.
Thus Eq. (27) reduces exactly to the energy above with (s=7\gamma/4);
there is no extra factor of two from discarding one orientation. Eq. (30)
is its minimum. Eq. (35) identifies its limit with the leading coefficient.
Equivalently, the error normalization follows from Corollary 2, Eq. (34).
The Lean theorem `seven_dimensional_error_24_of_published_bound` expresses
that last implication as a theorem with a bound hypothesis, not an axiom.

## Lower bound

Assume for contradiction that some unbounded sequence of scales has
energy below (24-\epsilon). The nonnegative summands and
(\exp(u)\ge1+u) give (s\langle x_i,x_j\rangle\le K) for all
distinct sites, with a single finite (K). Extract a convergent
subsequence of the unit tuples. The limits are unit and nonacute. Split
their Gram matrix by the graph of strictly negative entries.
Details of the positive null vector and the one-dimensional nullspace
of any connected singular block are in [PROOF.md, §2](PROOF.md).
The limiting rank is (10-r\le7), where (r) is the number of singular
blocks. Each singular block contains at least two sites, so (3\le r\le5).

When (r=3) or (4), the arguments in
[PROOF.md, §§3–5](PROOF.md) apply directly: none of those projection,
affine-dependence and signed scalar-selector arguments requires a
dimension-gap bound once the corresponding rank case is fixed. They
give (4k(k-1)=24). The two Lean theorems used here are
`physical_rank_k_ordered_energy` and `physical_rank_one_ordered_energy`.

When (r=5), all ten sites are exhausted by the singular blocks, so
they are five antipodal pairs in the limit. They give five orthonormal
limiting axes. The endpoint enumeration and orthogonal coordinate
change preserve the actual finite-time ordered energy. Apply the
multiscale projection estimates and the case argument in
[PROOF_N7_K3_MULTISCALE.md](PROOF_N7_K3_MULTISCALE.md) to obtain three
different unordered block pairs whose scaled centroid scores sum to at
least (-o(1)). Each block pair means four actual cross-site pairs and
their reversals. Taking the tangent lower bound for those terms and
nonnegativity for the others gives (E_s\ge24-o(1)).

### The sign-independent degenerate-three argument

Here is the version used in the latest Lean proof, in place of the
earlier sign split in the multiscale note. Denote the two opposite
heavy rays by group A, the singleton heavy ray by B, and the two finite
receivers by (r_1,r_2). Put (T=\sqrt{s}). Use the notation of the
multiscale note for scaled centroids (X_i), actual projection (P_i),
size parameters (N_i), errors (D_{ij}=K-X_i\cdot X_j), and
(g_A=G^{-1}v_A). Let (n_B=N_B). Put
(h_A=\sum_{i\in A}\alpha_i N_i) for the balanced left combination.
All (N_i/T\to0); (N_{r_1},N_{r_2}) stay bounded.

Balance the two left projected rays using the signed determinant in the
moving normal plane against the singleton direction. The two defining
coefficients have opposite signs and magnitudes comparable to the
respective (N_i), so the weights are positive and
(alpha_i N_i\asymp h_A). Their convex combination (P_A) has zero
determinant with (P_B), so (P_A=\rho P_B) exactly. Measuring in the
normalized singleton direction shows
(lvert\rho\rvert n_B=O(h_A)): it has a nonzero limiting norm, its dot
product with a normalized left ray is bounded, and its dot product with
(P_B) is comparable to (n_B).

Write (U=X_A\cdot X_B), where (X_A=\sum\alpha_i X_i), and
(E=K-U\ge0). The group correction estimate (1) gives
(lvert U-W\rvert\le a E+b) with (a,b\to0) and
(W=P_A\cdot P_B=\rho\lVert P_B\rVert^2).
It follows both that (W\le K+b) and, on a sufficiently late tail,
(E\le2(K-W+b)). Set
[
\ell=\max(0,-\rho),\quad
\theta=\frac{1}{1+\ell},\quad
\eta=\frac{\ell}{1+\ell}.
]
The projected aggregate (Q=\theta P_A+\eta P_B) has
(Q\cdot P_B=\max(0,W)\), hence bounded. Since (Q) lies on the
singleton line and (|P_B|\to\infty), (Q\to0).
Also (eta n_B=O(\theta h_A)) and
(	heta E\le2(K+b)+2\eta\lVert P_B\rVert^2).

For completeness, control the physical correction to a finite receiver
(r) for the actual combined centroid
(X_Q=\theta X_A+\eta X_B). Its row coefficients are
(g=\theta g_A+\eta g_B). For rows (i\in A) and the finite rows,
the profile bounds above give
(lvert g_i\rvert=O(\theta h_A N_i/T)).
The A-rows pair with the exact bounds (D_{ir}/T); since
(alpha_i N_i\asymp h_A), their total is
(o(1)\sum_{i\in A}\theta\alpha_i D_{ir}).
The finite rows contribute (O(\theta h_A/T^2)=o(1)).
At the singleton row, the pointwise row bound for A with B a singleton
is (O(E/T+h_A n_B/T^3)), by absorbing its single self-coupling term.
Its sharply improved self-row bound for B follows from its vanishing
self input (X_B\cdot a_B=0); even the generic
(O(n_B^2/T)) bound is enough here. Consequently
[
\lvert g_B^{(Q)}\rvert
=O(1/T+\eta n_B^2/T+\theta h_A n_B/T^3).
]
Multiply by (D_{Br}/T). Since
(D_{Br}\le K+N_B N_r=O(n_B)), the first and third terms give (o(1));
the middle is (o(1)\eta D_{Br}).
Combining all rows yields
[
 |X_Q\cdot X_r-Q\cdot P_r|
 \le o(1)\,[K-X_Q\cdot X_r]+o(1).
]
As (Q\to0) and (P_r) is bounded, this implies (X_Q\cdot X_r\to0)
by rearranging the inequality. For each receiver, choose an actual
anchor pair with score at least that convex average. The two receiver
limits lie on the same closed ray of the singleton's polar line:
they are perpendicular to the opposite pair and have nonpositive
dot products with the singleton. Thus their mutual score has a
nonnegative limit. This is the third distinct pair.

The above argument is implemented by `AWGNDegenerateThreeCanonical.lean`
and `AWGNDegenerateClippedReceivers.lean`; the global compactness and
rank dispatch are in `AWGNSevenDimensionalSquareDispatch.lean`.
The custom Cauchy completion square root is itself proved, by nested
monotone bisection, in `AWGNCompletionSquareRoot.lean`; using positive
square roots of (s) removes any restriction to a selected set of
scales.

## Upper bound and transfer

The construction is the stereographic construction in
[PROOF.md, §6](PROOF.md), which works verbatim here with three paired axes
and four singleton axes. In the Lean package, the general-gap theorem
`square_free_upper_uniform_budget_general` gives the upper bound
for (k=3,g=4) at every sufficiently large real scale. This has the
same asymptotic purpose as the paper's Proposition 5. Combining the
lower and upper bounds proves the variational limit. Finally use the
paper's Eq. (34) or Theorem 2 to get (K^*_{10,7}=24).
