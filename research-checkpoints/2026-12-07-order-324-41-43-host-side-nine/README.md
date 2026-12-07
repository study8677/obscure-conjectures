# Order 324, degrees 41/43: smaller side at most nine

Both size-ten host profiles are excluded, so every large ordinary bipartite base in this spectral row has smaller side at most nine. The argument also bounds each same-side co-mark count by four in bases of order at least 30. The row itself is not yet excluded.

See [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. Python checks the rational co-mark and rank thresholds independently; Lean checks the corresponding finite arithmetic tables with warnings treated as errors and prints their recursive axiom dependencies. The geometric rank argument is written mathematics.
