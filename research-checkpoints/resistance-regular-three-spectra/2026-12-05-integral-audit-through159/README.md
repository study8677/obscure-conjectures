# Exact exclusion at orders 150–159

All 30 necessary integral spectra from the two corrected
enumerators are excluded. [CASES.tsv](CASES.tsv) identifies
the corresponding arithmetic, analytic, or Gram certificate.
The justification and special analytical tails are in [PROOF.md](PROOF.md).

Run **bash replay.sh** from a full checkout with C++17, Python
3.9+ and SymPy, zstd, and standard shell tools. It regenerates
the roster and raw Gram streams and checks each archived exact
certificate without using a numerical solver.

Together with the [previous audit through 149](../2026-12-05-integral-audit-through149)
and the [quadratic exclusion](../2026-12-05-rank-one-quadratic-closure),
the consecutive lower bound is **160 vertices**. The general
existence question, full Lean formalization and independent
Codex review remain open.
