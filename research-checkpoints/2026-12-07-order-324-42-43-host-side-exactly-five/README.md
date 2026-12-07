# Order 324, degrees 42/43: the unique large base must have smaller side five

This excludes the four-vertex smaller side, leaving exactly five as a necessary condition for this spectral row. The row itself is not closed.

See [PROOF.md](PROOF.md). With Python 3 and Lean 4.36.0 on PATH run `bash replay.sh`. Python independently recomputes the exact 20-shape budget screen and its numerical bounds. Lean checks four closing arithmetic lemmas with warnings treated as errors and prints their recursive axiom dependencies. The geometric reduction is in the written proof.
