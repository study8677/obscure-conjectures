# Order 324, degrees 43/46: rank-four spectrum excluded

Pairwise tests in the middle and top Laplacian eigenspaces, followed by the directional moment tests on only admissible vector types, reduce the remaining Gram bases from 147,439 to 11,667. All 11,667 survivors are then excluded by exact integer certificates: 10,605 frame, 1,055 one-anchor and 7 two-anchor cases. This excludes just this spectrum.

Run `bash replay.sh` with a C++20 compiler, Python 3, and at least 150 MB temporary disk space. It fully recomputes the census. The [ledger](certificates/basis.summary) and [two census hashes](certificates/screen.sha256) identify the exact scope. The separate Python test independently computes the adjacency-state table and counts all bases rejected by an impossible anchor pair; it does not independently rerun all directional moment inequalities.

See the [proof](PROOF.md) and [final certificate counts](certificates/replay-meta.json) for the integer-only last stage.
