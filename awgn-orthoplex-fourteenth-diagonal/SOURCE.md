# Original statement and interface

Nikola Zlatanov, *Beyond Minimum Distance: The Optimal Leading Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical Codes*, [arXiv:2608.25805v1](https://arxiv.org/html/2608.25805v1).

| Reference | Meaning and scope here |
| --- | --- |
| Eqs. (27), (30) | Use ordered pairs, correlation shift by the optimal packing correlation, and scale $n\gamma/4$. The packing correlation is zero here. |
| Corollary 2, Eq. (34) | At fixed finite $(M,n)$ with packing correlation less than 1, normalized exact ML error differs from the optimal soft energy by $O((n\gamma)^{-1})$. This quantitative transfer is cited, not re-proved inside Lean. |
| Theorem 2, Eq. (35) | The common limit of the two optimized values is the optimal leading coefficient $K^*_{M,n}$. |
| Conjecture 1, Eq. (92) | The original range is $n\ge4$, $3\le k\le n-1$. This package fixes $n-k=14$ and leaves all other diagonals outside its claim. |

See [the paper-facing theorem](lean/AWGNGeneralFourteenthPaperLimit.lean). The exact ML conclusion explicitly takes the published error-transfer bound as a hypothesis. The energy result does not take it as a hypothesis.

