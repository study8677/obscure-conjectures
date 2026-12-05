# Revalidated integer spectra through order 87

The two corrected spectral enumerators give 16 integral candidate
spectra on orders 3 through 87. The attached exact tests exclude 13
using a one-dimensional spectral projector and the other three
using a two-dimensional one. Together with the
[replacement exclusion for quadratic spectra](../2026-12-05-rank-one-quadratic-closure)
and the irreducible-cubic argument in the
[prime-order proof](../2026-12-05-prime-order-obstruction/PROOF.md)
(which does not use primality in that factorization step), this
revalidates the consecutive lower bound **at least 88 vertices**
for the three-positive-eigenvalue problem. It does **not** restore
the former bound of 192, or claim existence at 88.

[PROOF.md](PROOF.md) explains the extra integer-projector constraints.
Run `bash replay.sh` with Python 3.9+, a C++17 compiler with 128-bit
integer support, and the other progress checkpoints in the same checkout.
It compares the two corrected input enumerations and every recorded
decision, and detects any remaining case. This is an exact
computational certificate, not a full Lean formalization.
