# Complete finite exclusion at order 192

There is no connected non-regular resistance-regular graph on
192 vertices whose Laplacian has exactly three distinct positive
eigenvalues. This is a finite order result; it does not resolve
the existence question at every order, and does not by itself
raise a consecutive lower bound past unresolved earlier orders.

* The [corrected spectral enumeration](../2026-12-05-quadratic-projector-correction)
  gives 47 necessary spectra at order 192, all integral.
* The [first order-192 audit](../2026-12-05-order-192-first)
  supplies exclusions for 35 of those spectra.
* The other twelve are matched one-to-one with their proof
  checkpoints in `spectra-map.tsv`. The last rank-five case
  has a [separate complete index](../2026-12-05-order-192-rank5-complete-index)
  of all 25 basis partitions.

Run `bash replay.sh --check-index` in a complete checkout to
validate the arithmetic roster, map all 47 cases without an
omission or duplicate, and verify that the rank-five index has
all its paths. Run `bash replay.sh` to invoke the individual
proof replays. The associated analytic arguments are in the
linked checkpoints. Run on a disposable checkout: historical
replays regenerate working files and may require substantial
time and disk. Tools include Python 3 with SymPy, C++17, zstd,
and standard shell utilities. Neither the finite verification
nor its index is a full Lean formalization or an independent
Codex review.
