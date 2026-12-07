# Order 324, degrees 42/43: the large base has smaller side four or five

The forced ordinary bipartite base cannot have smaller side of size one, two or three. Coupled with the earlier cap five, only sizes four and five remain. This is a reduction, not a closure of the spectral row.

See [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python recomputes the rank/cost dynamic program with exact rational arithmetic and prints surviving triples, including the optional bound with one extra ambient dimension reserved. Lean checks the listed arithmetic lemmas with warnings treated as errors and prints their recursive axiom dependencies. The geometric bounds and dynamic-program invariant are written mathematics.
