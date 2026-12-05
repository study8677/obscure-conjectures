# Revalidated integer spectra through order 107

The two exact integral enumeration methods have three candidates
in orders 105–107. The prior rank-one test excludes two. The only
remaining case has order 105, degrees 24 and 26, and positive
spectrum (3,20,28) with multiplicities (2,19,83).
The [high-basis certificate](PROOF.md) excludes it.

With the [integer audit through 104](../2026-12-05-integral-audit-through104),
the [corrected quadratic exclusion](../2026-12-05-rank-one-quadratic-closure)
and the irreducible-cubic obstruction, the revalidated consecutive
lower bound for three positive Laplacian eigenvalues is **108 vertices**.
This does not claim existence at 108 or restore the former estimate
of 192.

Run `bash replay.sh` with a complete checkout, C++17 with 128-bit
integer support, Python 3.9+, and Lean 4.36.0. It replays both integral
enumerations, the rank-one decisions and every rank-two clique
certificate. The final modular impossibility is a kernel-checked
arithmetic lemma; the complete graph argument is not formalized.
