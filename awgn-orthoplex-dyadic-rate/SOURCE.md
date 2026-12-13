# Source and scope

Nikola Zlatanov, *Beyond Minimum Distance: The Optimal Leading Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical Codes*, [arXiv:2608.25805v1](https://arxiv.org/abs/2608.25805v1), 26 August 2026.

- [§ III-A, Eq. (27)](https://arxiv.org/html/2608.25805v1#S3.SS1) uses a sum over ordered distinct-index pairs with exponent \((n\gamma/4)(\langle x_i,x_j\rangle-\rho^*_{M,n})\).
- [§ III-B, Eq. (30)](https://arxiv.org/html/2608.25805v1#S3.SS2) minimizes that energy over codebooks at each SNR. [Corollary 2, Eq. (34)](https://arxiv.org/html/2608.25805v1#S3.SS2) bounds the difference from optimized exact ML error normalized by \(B_\gamma^*\) by \(C/(n\gamma)\) on an eventual tail, for the fixed finite parameters here. The Lean transfer explicitly assumes this estimate, not a new proof of the communications result.
- [§ VII-B, Proposition 5, Eqs. (69)–(76)](https://arxiv.org/html/2608.25805v1#S7.SS2) gives the moving upper-bound geometry and its limiting soft energy. This supplement proves an explicit rational dyadic bound on the finite-SNR optimum, with a conservative threshold. It does not claim priority for a qualitative upper bound or optimality of its rate.
- The intended paper interpretation is the original intermediate range in [Conjecture 1, Eq. (92)](https://arxiv.org/html/2608.25805v1#S7.SS4), with \(n\ge4,\ 3\le k\le n-1,\ M=n+k\). The abstract unit-code construction in Lean permits \(k\ge1,\ g=n-k\ge1\); this does not extend the paper's packing offset or ML claim to \(k=1\).
