# Order 192, degree 28/30: only bipartite line-graph bases remain

This is a partial structural exclusion for degrees 28/30 with class sizes
42/150 and positive Laplacian spectrum 3, 24, 32, with multiplicity four
at 3. Every connected component of the subgraph induced by degree-30
vertices must be the line graph of a simple connected bipartite graph.
Every degree-30 vertex has 1–10 degree-28 neighbors. This does not
exclude the remaining bipartite cases.

See [derivation](DERIVATION.md). Run `python3 scripts/replay.py` to
recreate and compare the [certificate](certificates/exact.json)
using Python's standard library. The verifier checks the root-slice
and triangle-bound tables, not overall graph nonexistence.
