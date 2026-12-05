# Order 207 excluded: the remaining degree-20/21 root-one spectrum

The spectrum \(0^1,1^7,18^{62},23^{137}\) would require every
degree-21 vertex to have at least nine degree-20 neighbors.
That would exceed the mixed-edge budget from the largest
Laplacian eigenvalue. The [proof](PROOF.md) combines the
generalized-line analysis and exact exceptional low-mask checks.

Run `bash replay.sh` in a full checkout with C++17, Python 3
and standard shell tools. The only other order-207 spectrum
was [already excluded](../2026-12-05-order-207-rank-two/).
This closes order 207 individually, not the still-open lower
order 204.
