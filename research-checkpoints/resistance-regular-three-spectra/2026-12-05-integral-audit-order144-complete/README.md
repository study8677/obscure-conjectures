# Complete finite exclusion at order 144

No connected nonregular resistance-regular graph on 144 vertices
has exactly three distinct positive Laplacian eigenvalues.
Both corrected integral enumerators give 17 possibilities, and
the [coverage proof](PROOF.md) accounts for all of them. In the
last seven basis partitions, the support screen rejects 543,257
bases and independent exact projection or Farkas checks reject
all 2,658 remaining bases.

Together with the [consecutive audit through 143](../2026-12-05-integral-audit-through143),
the [isolated audits of 145 and 146](../2026-12-05-integral-audit-orders145-146)
and the [quadratic-spectrum closure](../2026-12-05-rank-one-quadratic-closure),
this establishes the consecutive lower bound **147 vertices**.
It does not resolve existence at larger orders.

Run **bash replay.sh** in a complete checkout to reproduce
the integral roster, rank-screen ledgers, seven final basis
partitions and all new residual certificates. Pass **--all**
to replay the six earlier checkpoints covering the other
cases and partitions. The replay requires C++17, Python 3.9+,
zstd and standard shell tools; it invokes no numerical solver.
The seven final partitions replay in parallel. This is not a
full Lean formalization or independent Codex review.
