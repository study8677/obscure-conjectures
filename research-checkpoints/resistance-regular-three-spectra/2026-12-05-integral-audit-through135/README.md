# Revalidated integer spectra through order 135

This extends the [audit through 127](../2026-12-05-integral-audit-through127).
Both conservative integral enumerators agree on every candidate in
orders 128–135. The existing rank screens leave exactly four.

- Order 128, degree 45/46: an exact signed rank-one projector
  argument excludes the spectrum ((8,36,48)), with an independent
  rational-arithmetic certificate and checker.
- Orders 128, 132 and 135: exact high-basis interval and congruence
  certificates exclude the remaining three rank-three spectra.

The arguments and certificate coverage are in [PROOF.md](PROOF.md).
Together with the [quadratic-spectrum exclusion](../2026-12-05-rank-one-quadratic-closure),
this yields the consecutive lower bound of **136 vertices** for a
connected nonregular resistance-regular graph with exactly three
distinct positive Laplacian eigenvalues. It gives no existence
claim at order 136. The original existence question is still open.

Run `bash replay.sh` from a full branch checkout with C++17, Python
3.9+ and standard shell utilities. This re-enumerates the integral
roster, compares both enumerators and all inherited screen outputs,
recomputes the full rank-three certificates, and independently
rechecks the finite inequalities in the rank-one proof. This is a
partial result, not a Lean formalization or independent Codex review.
