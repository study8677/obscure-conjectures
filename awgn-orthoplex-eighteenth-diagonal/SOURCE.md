# Source and exact scope

Nikola Zlatanov, *Beyond Minimum Distance: The Optimal Leading
Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical
Codes*, [arXiv:2608.25805v1](https://arxiv.org/abs/2608.25805v1),
26 August 2026. The [versioned text](https://arxiv.org/html/2608.25805v1)
states Conjecture 1 as Eq. (92) in §VII-D. It concerns fixed \(n\ge 4\), \(M=n+k\), and
\(3\le k\le n-1\), and proposes \(K^*_{n+k,n}=4k(k-1)\). Here
\(n=k+18\), so \(M=2k+18\) and the original hypotheses hold.

The upper bound comes from the paper's multiscale construction, also
formalized for every gap in the Lean sources. The bridge from the
optimal soft energy to the normalized optimal exact error is the
vanishing bound in Corollary 2, Eq. (34). The Lean
transfer statement takes an explicit positive threshold and constant
bound of the form \(C/(n\gamma)\). The Gaussian approximation is not
reproved by this package. Theorem 2, Eq. (35), identifies the common
limit as the leading coefficient. The paper's Eq. (27) gives the scale
\(s=n\gamma/4\) at orthoplex packing correlation zero; the latter fact
is separately proved by the Lean packing interface.

The novel scope here is the lower bound restricted to the eighteenth
diagonal. No announcement of priority or claim of a general solution
is made.
