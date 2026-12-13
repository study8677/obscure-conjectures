# AWGN orthoplex conjecture: the eighteenth diagonal

For every integer \(k\ge3\), on the diagonal \(n=k+18\), the limiting
optimal coefficient in [Zlatanov's Conjecture 1](https://arxiv.org/html/2608.25805v1)
is \(4k(k-1)\). The proof is restricted to this diagonal, not to all
\(3\le k<n\).

The exact Lean statement for the optimized soft energy is
`AwgnCompletion.eighteenth_diagonal_soft_optimum_limit`. The transfer to
normalized optimal exact ML error is
`AwgnCompletion.eighteenth_diagonal_error_limit_of_published_bound`.
Its hypothesis uses the original paper's Eq. (34), rather than
re-proving the Gaussian approximation.

- [Proof and scope](PROOF.md)
- [Source identification](SOURCE.md)
- [Reproduction](VERIFICATION.md)
- [Independent review status](REVIEW_STATUS.md)
