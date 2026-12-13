# Source target (full intermediate orthoplex range)

Nikola Zlatanov, *Beyond Minimum Distance: The Optimal Leading Coefficient in
the High-SNR Error-Probability Expansion for AWGN Spherical Codes*, [arXiv:2608.25805v1](https://arxiv.org/abs/2608.25805v1), 26 August 2026.

- [§ VII-D, Conjecture 1, Eq. (92)](https://arxiv.org/html/2608.25805v1#S7.SS4):
  for each fixed \(n\ge4\), \(3\le k\le n-1\), the conjectured equality is
  \(K^*_{n+k,n}=4k(k-1)\). This project targets all the stated \(n,k\) in Conjecture 1. The conjecture concerns optimized, SNR-dependent
  codebooks, not a single packing-optimal codebook held fixed.
- The ordered-pair energy in Eq. (27) uses exponent
  \((n\gamma/4)(\langle x_i,x_j\rangle-\rho^*_{M,n})\).
  [§ III-B, Eq. (30)](https://arxiv.org/html/2608.25805v1#S3.SS2) defines
  \(V_\gamma(M,n)\) as its minimum over all unit-sphere codebooks; it does not
  restrict the minimum to packing-optimal codebooks. The orthoplex range
  gives \(\rho^*_{M,n}=0\), including the entire target range.
  The Lean minimum is over labelled unit tuples. The compact minimum
  agrees with the distinct-codebook infimum by density, and a collision
  cannot minimize for sufficiently high SNR (see the proof's minimum
  comparison).
- [§ III-B, Corollary 2, Eq. (34)](https://arxiv.org/html/2608.25805v1#S3.SS2)
  gives a vanishing \(O((n\gamma)^{-1})\) difference between the normalized
  optimized exact ML error and \(V_\gamma\), for fixed finite \(M,n\) with
  \(M\ge2\) and \(\rho^*_{M,n}<1\). Lean's paper-facing wrapper takes the
  published eventual absolute bound as a premise; it does not reprove the
  communications-theoretic transfer. [Theorem 2, Eq. (35)](https://arxiv.org/html/2608.25805v1#S3.SS3)
  identifies the two high-SNR limits with \(K^*_{M,n}\).
- [§ VII-B, Proposition 5, Eqs. (69)–(76)](https://arxiv.org/html/2608.25805v1#S7.SS2)
  supplies the upper bound in the nonterminal range. The original paper is
  explicit that the global matching lower bound was not proved in v1.
  On 13 December 2026 a targeted title/identifier search did not surface an
  independent proof or counterexample for the full intermediate range; this limited search is
  not evidence of exhaustive priority.
