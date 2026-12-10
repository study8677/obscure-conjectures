# Source and scope

Primary source: Nikola Zlatanov, *Beyond Minimum Distance: The Optimal Leading Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical Codes*, [arXiv:2608.25805v1](https://arxiv.org/html/2608.25805v1), 26 August 2026.

- Section VII-D, Conjecture 1 / Eq. (92): for fixed $n\ge4$ and $3\le k\le n-1$, the conjectured value is $K^*_{n+k,n}=4k(k-1)$. The preceding paragraph and Table I report only a global upper bound in the intermediate region. This directory treats only $n=k+6$, with $k\ge3$; it does not modify the quantifiers of this restricted statement or claim the other diagonals.
- Eqs. (27) and (30): the Gaussian soft-packing energy is summed over **ordered** distinct codeword pairs; its exponent is $(n\gamma/4)(\langle x_i,x_j\rangle-\rho^*_{M,n})$. Here $M=n+k=2k+6$ and the best packing correlation is zero, so the centered objective is the ordered exponential energy at scale $n\gamma/4$.
- Corollary 2 / Eq. (34): normalized optimized exact ML error differs from the optimized soft minimum by $O((n\gamma)^{-1})$ for fixed $(M,n)$. Theorem 2 / Eq. (35) identifies the common limit with the coefficient $K^*_{M,n}$. The transfer is explicit in Lean: the bound is a theorem premise, not an added axiom or a formalization of the receiver analysis.
- Section VII-B / Eq. (76) gives the original upper bound. The matching geometric lower bound is the new part here; the package also proves a matching upper bound directly.

Source statement and equation numbers were rechecked against v1 on 2026-12-10. A targeted public literature search that day (paper identifier, author, and the specific orthoplex coefficient/diagonal) did not turn up an independent proof of this diagonal predating this project. This is a record of search scope, not a claim of exhaustive priority.
