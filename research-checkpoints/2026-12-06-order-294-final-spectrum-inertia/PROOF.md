# Order 294: the final spectrum is impossible

This eliminates the entire remaining order-294 spectrum, not merely a range of mixed cuts. It is a finite-order exclusion for the resistance-regular graph problem, not a resolution of the all-orders conjecture.

**Inputs.** The [remaining-spectrum reduction](../2026-12-06-order-294-25-26-no-19-21/PROOF.md) gives 122 vertices of degree 26 (highs), 172 of degree 25 (lows), and positive Laplacian spectrum $3^{[8]},21^{[76]},28^{[209]}$. It also gives at most 20 low neighbors at every high, so the high-induced degree is at least six. The [full-range component inventory](../2026-12-06-order-294-unrestricted-q-cap25/PROOF.md) applies at every possible mixed cut, because the maximum low mixed degree cannot exceed 25. Its consequences needed here are:
1. A high component other than an ordinary paired-port base has at most 13 vertices. In the ordinary case the other types are the 7-, 9-, 11- and 13-cliques and the line graphs of K5 and the octahedral graph (10 and 12 edges). The retained exceptional profiles have sizes 7, 8, 10 or 12, including the mixed 9+3 profile. The separate exclusion of the eight-high crown is not needed here.
2. In a paired-port component there are $t$ ordinary hosts of degree $D=8$ or $12$, linked to degree-two ports. The component’s high vectors are the positive incidence vectors of its $Dt$ host–port edges, so its Gram matrix is $B^{\mathsf T}B$ for that incidence matrix $B$; see the [host–port representation](../2026-12-06-order-294-25-26-cut-1960-projection/PROOF.md).

Set $Q=28I-L$ and let $H$ be the high vertex set. The eigenvalues of $Q$ are $28,25^{[8]},7^{[76]},0^{[209]}$. Thus $Q-7I$ has exactly nine strictly positive eigenvalues. A subspace of dimension greater than nine contains a nonzero vector orthogonal to its nine-dimensional positive eigenspace; on such a vector the quadratic form of $Q-7I$ is nonpositive.

On the other hand, $Q[H]=2I+A_H$ is block diagonal by the high components. Each small component supplies a strictly positive direction for the quadratic form of $Q[H]-7I$: its all-ones vector gives $\sum_v(\deg_H(v)-5)$, which is at least its size. This component contributes at most 13 vertices per direction.

In a paired-port component, write $B=\binom{U}{V}$ with host rows $U$. Every column belongs to exactly one host row, and each host row has $D$ ones, so $UU^{\mathsf T}=DI_t$. For $x=U^{\mathsf T}z$ with $z\ne0$, we obtain
$$
\begin{aligned}
 x^{\mathsf T}(B^{\mathsf T}B-7I)x
 &=\|UU^{\mathsf T}z\|^2+\|VU^{\mathsf T}z\|^2-7\|U^{\mathsf T}z\|^2\\
 &=D(D-7)\|z\|^2+\|VU^{\mathsf T}z\|^2>0.
\end{aligned}
$$
The injectivity of $U^{\mathsf T}$ gives a $t$-dimensional positive subspace, at a cost of at most 12 vertices per direction. This argument covers all possible base sizes and all ways to pair ports.

The direct sum of the block subspaces is positive and has dimension at least $\lceil122/13\rceil=10$. Extending by zero outside $H$ gives the same positive subspace for $Q-7I$. This contradicts its positive eigenspace dimension nine. Therefore the spectrum is impossible.
