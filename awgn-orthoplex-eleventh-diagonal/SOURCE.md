# Original statement and interface

Nikola Zlatanov, *Beyond Minimum Distance: The Optimal Leading Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical Codes*, [arXiv:2608.25805v1](https://arxiv.org/html/2608.25805v1).

| Reference | Meaning and scope here |
| --- | --- |
| Eqs. (27), (30) | Use ordered pairs, correlation shift by the optimal packing correlation, and scale $n\gamma/4$. The packing correlation is zero here. |
| Corollary 2, Eqs. (34) and (35) | At fixed finite $(M,n)$ with packing correlation less than 1, normalized exact ML error differs from the minimum soft energy by a term tending to zero; the common limit is $K^*_{M,n}$. This transfer is cited, not re-proved inside Lean. |
| Conjecture 1, Eq. (92) | The original range is $n\ge4$, $3\le k\le n-1$. This package fixes $n-k=11$ and leaves all other diagonals outside its claim. |

See [the paper-facing theorem](lean/AWGNGeneralEleventhPaperLimit.lean). The exact ML conclusion explicitly takes the published error-transfer bound as a hypothesis. The energy result does not take it as a hypothesis.

On 2026-12-11 UTC, searches for the paper identifier with the conjecture and for a proof of the eleventh diagonal found the original conjecture and reproductions of its abstract; no prior proof or counterexample for this diagonal was located in those sources. This is a search result, not a claim of exhaustive priority.
